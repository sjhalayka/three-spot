// ============================================================================
//  Three-Spot -  the Saskatchewan card game
//  Single-file C++17 / OpenGL 4.3 / GLUT (freeglut) / GLEW
//
//  * Single player against computer players (three strengths)
//  * Tutorial with a coach that suggests what to do on every turn, and why
//  * Network play for 2-4 people; the computer fills empty seats
//
//  BUILD
//    Debian/Ubuntu   sudo apt install g++ freeglut3-dev libglew-dev
//                    g++ -std=c++17 -O2 Three-Spot.cpp -o Three-Spot -lglut -lGLEW -lGL -pthread
//    Fedora          sudo dnf install gcc-c++ freeglut-devel glew-devel
//                    (same g++ line)
//    Windows/MSYS2   pacman -S mingw-w64-ucrt-x86_64-{gcc,freeglut,glew}
//                    g++ -std=c++17 -O2 Three-Spot.cpp -o Three-Spot.exe -lfreeglut -lglew32 -lopengl32 -lws2_32
//    Windows/MSVC    vcpkg install freeglut glew
//                    cl /std:c++17 /O2 /EHsc Three-Spot.cpp freeglut.lib glew32.lib opengl32.lib ws2_32.lib
//    (macOS stops at OpenGL 4.1, so this cannot run there.)
//
//  RUN
//    ./Three-Spot                        menus
//    ./Three-Spot --solo                 straight into a game against the computer
//    ./Three-Spot --tutorial             learn the game with the coach
//    ./Three-Spot --host                 open a table other people can join
//    ./Three-Spot --join 192.168.1.20    join a table (add :port if it is not 5253)
//    ./Three-Spot --name Olga --port 5253 --size 1600x900 --fullscreen
//    ./Three-Spot --solo --pass 2        pass 0, 1 or 2 cards to your partner each hand
//    ./Three-Spot --selftest             check rules, computer players and networking
//
//  Playing over the internet: the host forwards TCP port 5253 on their router
//  and gives the others their public address. On a home network, tables show up
//  in the Join screen by themselves. Traffic is not encrypted.
//
//  The rules follow the common 32-card game. Minimum bid, the number of
//  cards partners pass each other, the 62-point rule and the "bid to go out"
//  rule can be changed before each game.
//
//  Passing: after the deal and before the bidding, everyone gives 0, 1 or 2 cards
//  face down to their partner. All four choose at the same time, and nobody sees
//  what they were given until everyone has passed.
//
//  Type: outlines of Zilla Slab SemiBold (Copyright 2017 The Mozilla Foundation)
//  and Fira Sans Medium (Copyright 2012-2016 The Mozilla Foundation and
//  Telefonica S.A.) are embedded below under the SIL Open Font License 1.1,
//  https://openfontlicense.org
// ============================================================================


#define _CRT_SECURE_NO_WARNINGS


#if defined(_WIN32)
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#else
#include <arpa/inet.h>
#include <cerrno>
#include <csignal>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <unistd.h>
#endif


#include "GL/glew.h"
#include "GL/freeglut.h"
#pragma comment(lib, "freeglut")
#pragma comment(lib, "glew32")
#pragma comment(lib, "ws2_32")





#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <future>
#include <memory>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u8 = uint8_t;  using u16 = uint16_t;  using u32 = uint32_t;  using u64 = uint64_t;
using std::string;   using std::vector;

static double now() {
    using namespace std::chrono;
    static const auto t0 = steady_clock::now();
    return duration<double>(steady_clock::now() - t0).count();
}

// ============================================================================
//  1. CARDS AND RULES
// ============================================================================
//
//  A card is 0..31: suit*8 + rank. Rank 0 is the lowest card of the suit, which
//  is the 3 in spades, the 5 in hearts and the 7 in diamonds and clubs. So
//  comparing numbers inside a suit is the same as comparing the cards.

enum Suit { SPADES, HEARTS, DIAMONDS, CLUBS, NOTRUMP, UNDECIDED };
static const char* const SUIT_NAME[] = { "spades", "hearts", "diamonds", "clubs", "no trump", "?" };
static const int THREE_SPADES = 0, FIVE_HEARTS = 8;

static int  suitOf(int c) { return c >> 3; }
static int  rankOf(int c) { return c & 7; }
static u32  bit(int c) { return 1u << c; }
static u32  suitMask(int s) { return s < 4 ? 0xFFu << (s * 8) : 0u; }
static int  cardPoints(int c) { return c == FIVE_HEARTS ? 5 : c == THREE_SPADES ? -3 : 0; }
static int  partner(int seat) { return (seat + 2) & 3; }
static int  teamOf(int seat) { return seat & 1; }
static int  bits(u32 m) {
    m -= m >> 1 & 0x55555555u; m = (m & 0x33333333u) + (m >> 2 & 0x33333333u);
    return int(((m + (m >> 4)) & 0x0F0F0F0Fu) * 0x01010101u >> 24);
}
static int  lowBit(u32 m) { return bits((m & (0u - m)) - 1u); }
static string rankName(int c) {
    static const char* const R[] = { "7", "8", "9", "10", "J", "Q", "K", "A" };
    return c == THREE_SPADES ? "3" : c == FIVE_HEARTS ? "5" : R[rankOf(c)];
}

//  A bid is stored as points*2, plus 1 for no trump, so "7" < "7 no" < "8".
enum { BID_NONE = 255, BID_PASS = 0 };
static int    bidPoints(int b) { return b >> 1; }
static bool   bidNo(int b) { return (b & 1) != 0; }
static string bidName(int b) {
    if (b == BID_NONE) return "";
    if (b == BID_PASS) return "pass";
    return std::to_string(bidPoints(b)) + (bidNo(b) ? " no" : "");
}

static u32 legalPlays(u32 hand, int ledSuit) {
    u32 follow = ledSuit < 0 ? 0 : hand & suitMask(ledSuit);
    return follow ? follow : hand;
}
static bool beats(int a, int b, int trump) {          // does a, played later, beat b?
    if (suitOf(a) == suitOf(b)) return a > b;
    return suitOf(a) == trump;
}

static const int PASS_MAX = 2;
struct Rules {
    u8   minBid = 6;      // 5, 6 or 7
    u8   pass = 0;        // cards given face down to your partner before the bidding: 0, 1 or 2
    bool sixtyTwo = true;   // a made no-trump bid moves the target from 52 to 62
    bool bidToGoOut = true;  // within 7 of the target, only the bidding side can add points
};

enum Phase : u8 { PH_LOBBY, PH_PASS, PH_BID, PH_TRUMP, PH_PLAY, PH_TRICK, PH_HAND, PH_OVER };
enum Kind : u8 { SEAT_HUMAN, SEAT_AI, SEAT_AWAY };   // AWAY: a person dropped out, computer is playing

struct HandResult { u8 bidder, bid, trump; int8_t pts[2]; int16_t gain[2], score[2]; };

//  Everything one player is allowed to know. The screen, the network and the
//  computer players all work from this, so nobody can see hidden cards.
struct View {
    u8  phase = PH_LOBBY;
    u32 seq = 0;                       // goes up with every change; stops stale clicks
    u8  me = 0, dealer = 0, turn = 0;
    Rules rules;
    u8  bids[4] = { BID_NONE, BID_NONE, BID_NONE, BID_NONE };
    u8  contract = 0, bidder = 0, trump = UNDECIDED;
    u32 hand = 0;                      // my cards only
    bool passed[4] = {};               // who has chosen their cards to pass
    u32 gave = 0, got = 0;             // mine only: cards I passed, and cards I was passed once everyone is done
    u8  nPlayed = 0;                   // cards played this hand, in order
    u8  played[32] = {};
    u8  firstLeader = 0;
    int16_t score[2] = { 0, 0 };
    int16_t target = 52;
    u16 handNo = 0;
    u8  winner = 255;                  // winning team
    vector<HandResult> history;
    string name[4];
    u8  kind[4] = { SEAT_AI, SEAT_AI, SEAT_AI, SEAT_AI };
    bool ready[4] = {};
    u8  level = 1;
    u8  hostSeat = 0;
    u16 port = 0;                      // only set for the host's own lobby

    bool myMove() const {                                             // everyone passes at once; otherwise it goes round
        return phase == PH_PASS ? !passed[me] : (phase == PH_BID || phase == PH_TRUMP || phase == PH_PLAY) && turn == me;
    }
    int highBid() const { int h = 0; for (int b : bids) if (b != BID_NONE) h = std::max(h, b); return h; }
    bool legalBid(int b) const {
        int h = highBid();
        if (b == BID_PASS) return !(me == dealer && h == 0);          // dealer is stuck if all pass
        if (b < rules.minBid * 2 || b > 25) return false;
        return me == dealer ? b >= h : b > h;                         // dealer may take it for the same
    }
};

struct TrickInfo { int leader, winner, points, n; int card[4]; };     // card[i] played by (leader+i)&3

//  Replays the cards played so far. Returns finished tricks plus the one in progress.
static vector<TrickInfo> tricksOf(const View& v) {
    vector<TrickInfo> out;
    int leader = v.firstLeader;
    for (int i = 0; i < v.nPlayed; i += 4) {
        TrickInfo t{ leader, leader, 1, 0,{ -1, -1, -1, -1 } };
        int best = -1;
        for (int k = 0; k < 4 && i + k < v.nPlayed; ++k) {
            int c = v.played[i + k];
            t.card[t.n++] = c;
            t.points += cardPoints(c);
            if (best < 0 || beats(c, best, v.trump)) { best = c; t.winner = (leader + k) & 3; }
        }
        out.push_back(t);
        leader = t.winner;
    }
    return out;
}
static int cardsLeft(const View& v, int seat) {
    int n = 8;
    for (auto& t : tricksOf(v)) for (int k = 0; k < t.n; ++k) if (((t.leader + k) & 3) == seat) --n;
    return n;
}
static void pointsSoFar(const View& v, int pts[2]) {
    pts[0] = pts[1] = 0;
    for (auto& t : tricksOf(v)) if (t.n == 4) pts[teamOf(t.winner)] += t.points;
}

//  What a hand is worth to each side once the points are in.
static void scoreHand(const Rules& r, int bid, int bidTeam, const int pts[2], const int score[2],
    int target, int gain[2]) {
    int mult = bidNo(bid) ? 2 : 1, other = 1 - bidTeam;
    gain[bidTeam] = pts[bidTeam] >= bidPoints(bid) ? pts[bidTeam] * mult : -bidPoints(bid) * mult;
    gain[other] = pts[other];
    if (r.bidToGoOut && score[other] >= target - 7 && gain[other] > 0) gain[other] = 0;
}

struct Game {
    View v;                 // v.hand and v.me are filled in per viewer
    u32  hands[4] = {};
    u32  given[4] = {}, received[4] = {};               // cards passed this hand, by seat
    std::mt19937_64 rng;

    explicit Game(u64 seed) : rng(seed) {}

    void start() {
        v.score[0] = v.score[1] = 0;
        v.target = 52; v.winner = 255; v.handNo = 0; v.history.clear();
        v.dealer = u8(rng() & 3);
        deal();
    }
    void deal() {
        int deck[32];
        for (int i = 0; i < 32; ++i) deck[i] = i;
        for (int i = 31; i > 0; --i) std::swap(deck[i], deck[std::uniform_int_distribution<int>(0, i)(rng)]);
        for (int i = 0; i < 4; ++i) { hands[i] = given[i] = received[i] = 0; v.passed[i] = false; }
        for (int i = 0; i < 32; ++i) hands[i & 3] |= bit(deck[i]);
        for (u8& b : v.bids) b = BID_NONE;
        v.contract = 0; v.trump = UNDECIDED; v.nPlayed = 0;
        v.phase = v.rules.pass ? PH_PASS : PH_BID; v.turn = (v.dealer + 1) & 3;
        v.handNo++; v.seq++;
        for (bool& r : v.ready) r = false;
    }
    View viewFor(int seat) const { View o = v; o.me = u8(seat); o.hand = hands[seat]; o.gave = given[seat]; o.got = received[seat]; return o; }

    bool bid(int seat, int b) {
        if (v.phase != PH_BID || seat != v.turn || !viewFor(seat).legalBid(b)) return false;
        v.bids[seat] = u8(b);
        v.seq++;
        if (b != BID_PASS) { v.contract = u8(b); v.bidder = u8(seat); }
        if (seat != v.dealer) { v.turn = (v.turn + 1) & 3; return true; }
        v.turn = v.firstLeader = v.bidder;
        if (bidNo(v.contract)) { v.trump = NOTRUMP; v.phase = PH_PLAY; }
        else v.phase = PH_TRUMP;
        return true;
    }
    bool chooseTrump(int seat, int s) {
        if (v.phase != PH_TRUMP || seat != v.turn || s < 0 || s > 3) return false;
        v.trump = u8(s); v.phase = PH_PLAY; v.seq++;
        return true;
    }
    //  Nothing changes hands until all four have chosen. v.seq stays put until then,
    //  so one player's choice never makes another player's choice look out of date.
    bool pass(int seat, u32 cards) {
        if (v.phase != PH_PASS || v.passed[seat] || (cards & ~hands[seat]) || bits(cards) != v.rules.pass) return false;
        given[seat] = cards; v.passed[seat] = true;
        for (bool p : v.passed) if (!p) return true;
        for (int s = 0; s < 4; ++s) { received[s] = given[partner(s)]; hands[s] = (hands[s] & ~given[s]) | received[s]; }
        v.phase = PH_BID; v.seq++;
        return true;
    }
    int ledSuit() const { return v.nPlayed & 3 ? suitOf(v.played[v.nPlayed & ~3]) : -1; }
    bool play(int seat, int c) {
        if (v.phase != PH_PLAY || seat != v.turn || c < 0 || c > 31) return false;
        if (!(legalPlays(hands[seat], ledSuit()) & bit(c))) return false;
        hands[seat] &= ~bit(c);
        v.played[v.nPlayed++] = u8(c);
        v.seq++;
        if (v.nPlayed & 3) v.turn = (v.turn + 1) & 3;
        else { v.turn = u8(tricksOf(v).back().winner); v.phase = PH_TRICK; }
        return true;
    }
    int waitingOn() const {                            // a seat that has something to decide
        if (v.phase == PH_PASS) for (int s = 0; s < 4; ++s) if (!v.passed[s]) return s;
        return v.turn;
    }
    bool act(int seat, int x) {                        // x: a bid, a suit, a set of cards to pass, or a card
        return v.phase == PH_BID ? bid(seat, x) : v.phase == PH_TRUMP ? chooseTrump(seat, x) : v.phase == PH_PASS ? pass(seat, u32(x)) : play(seat, x);
    }
    void gatherTrick() {                               // after everyone has seen the trick
        if (v.phase != PH_TRICK) return;
        v.seq++;
        if (v.nPlayed < 32) { v.phase = PH_PLAY; return; }
        int pts[2], gain[2], score[2] = { v.score[0], v.score[1] };
        pointsSoFar(v, pts);
        int bt = teamOf(v.bidder);
        scoreHand(v.rules, v.contract, bt, pts, score, v.target, gain);
        HandResult h{};
        h.bidder = v.bidder; h.bid = v.contract; h.trump = v.trump;
        for (int t = 0; t < 2; ++t) {
            v.score[t] = int16_t(v.score[t] + gain[t]);
            h.pts[t] = int8_t(pts[t]); h.gain[t] = int16_t(gain[t]); h.score[t] = v.score[t];
        }
        if (v.rules.sixtyTwo && bidNo(v.contract) && gain[bt] > 0) v.target = 62;
        v.history.push_back(h);
        if (v.score[bt] >= v.target) v.winner = u8(bt);                 // bidders count first
        else if (v.score[1 - bt] >= v.target) v.winner = u8(1 - bt);
        v.phase = v.winner < 2 ? PH_OVER : PH_HAND;
        for (bool& r : v.ready) r = false;
    }
    void nextHand() { v.dealer = (v.dealer + 1) & 3; deal(); }
};

// ============================================================================
//  2. COMPUTER PLAYERS
// ============================================================================
//
//  The Medium and Hard players imagine many deals that fit everything they have
//  seen (their own cards, who failed to follow suit, what everybody bid), solve
//  each one exactly with the search below, and pick whatever wins the *match*
//  most often on average. They are given a View, so they never see your cards.

//  Exact solver: how many points do seats 0 and 2 take from here if everyone
//  plays perfectly with all hands face up?
class Solver {
    struct Entry { u64 key; int8_t lo, hi; };
    vector<Entry> table;
    static const u32 SIZE = 1u << 17;
    u32 h[4] = {};
    int trump = 4;
    const std::atomic<bool>* stop = nullptr;

    //  seq[s][m]: who owns the live cards m of suit s, from the top down, two bits
    //  each. Positions that differ only in which ranks have gone share an entry.
    u32 seq[4][256];
    u64 key(int leader, u32 all) const {
        u64 a = u64(seq[0][all & 255]) | u64(seq[1][all >> 8 & 255]) << 20 | u64(seq[2][all >> 16 & 255]) << 40;
        u64 b = u64(seq[3][all >> 24]) | u64(leader) << 20 | u64(trump) << 24 | u64(all & 1) << 28 | u64(all >> 8 & 1) << 29;
        u64 k = a * 0x9E3779B97F4A7C15ull;
        k = (k ^ (k >> 32)) + b * 0xC2B2AE3D27D4EB4Full;
        k ^= k >> 29; k *= 0xD6E8FEB86659FD93ull; k ^= k >> 32;
        return k;
    }
    int order(int c, int n, int seat, int best, int bestSeat, int pot) const {
        int r = rankOf(c), cp = cardPoints(c);
        if (n == 0) {
            u32 sm = suitMask(suitOf(c)), above = sm & ~(bit(c) * 2 - 1);
            u32 l = h[(seat + 1) & 3], p = h[partner(seat)], rr = h[(seat + 3) & 3];
            u32 over = (l | rr) & above, tm = trump == suitOf(c) ? 0 : suitMask(trump);
            bool ruffed = (!(l & sm) && (l & tm)) || (!(rr & sm) && (rr & tm));
            int s = r * 2;
            if (!over) s += ruffed ? -5 : 20;
            else if ((p & sm) > over) s += 14;                  // partner can win it
            return c == FIVE_HEARTS && over ? s - 30 : s;
        }
        bool win = beats(c, best, trump), mate = partner(seat) == bestSeat;
        if (win) return (n == 3 ? 40 - r : 25 + r) + pot * 4 + cp * 5 - (mate ? 25 : 0) - (suitOf(c) == trump ? 2 : 0);
        return (mate ? cp * 8 : -cp * 8) - r - (suitOf(c) == trump ? 6 : 0);
    }
public:
    long nodes = 0;
    Solver() : table(SIZE, Entry{ 0, 0, 0 }) {}

    //  Cards worth trying: of touching cards in one hand only one is needed,
    //  except that the 5 and the 3 always count as different.
    static int distinct(u32 legal, u32 mine, u32 live, int* out) {
        int n = 0;
        for (int s = 0; s < 4; ++s) {
            bool chain = false;
            for (int c = s * 8 + 7; c >= s * 8; --c) {
                if (!(live & bit(c))) continue;
                if (!(mine & bit(c))) { chain = false; continue; }
                if (!(legal & bit(c))) continue;
                if (!chain || cardPoints(c)) out[n++] = c;
                chain = true;
            }
        }
        return n;
    }

    void set(const u32 hands[4], int t, const std::atomic<bool>* cancel = nullptr) {
        for (int i = 0; i < 4; ++i) h[i] = hands[i];
        trump = t; stop = cancel;
        for (int s = 0; s < 4; ++s) {
            seq[s][0] = 1;
            for (u32 m = 1; m < 256; ++m) {
                u32 c = bit(s * 8 + lowBit(m));
                u32 o = h[1] & c ? 1 : h[2] & c ? 2 : h[3] & c ? 3 : 0;
                seq[s][m] = seq[s][m & (m - 1)] << 2 | o;
            }
        }
    }

    //  Start of a trick.
    int lead(int leader, int a, int b) {
        u32 all = h[0] | h[1] | h[2] | h[3];
        if (!all) return 0;
        int tricks = bits(h[leader]);
        int lo = all & bit(THREE_SPADES) ? -3 : 0, hi = tricks + (all & bit(FIVE_HEARTS) ? 5 : 0);
        if (lo >= b) return lo;
        if (hi <= a) return hi;
        if (tricks == 1) return trick(0, leader, -1, -1, -1, 0, 0, a, b);
        u64 k = key(leader, all);
        Entry& e = table[k & (SIZE - 1)];
        if (e.key == k) {
            lo = std::max<int>(lo, e.lo); hi = std::min<int>(hi, e.hi);
            if (lo >= b || lo == hi) return lo;
            if (hi <= a) return hi;
        }
        a = std::max(a, lo); b = std::min(b, hi);
        int r = trick(0, leader, -1, -1, -1, 0, 0, a, b);
        if (stop && stop->load(std::memory_order_relaxed)) return r;
        if (e.key != k) { e.key = k; e.lo = int8_t(lo); e.hi = int8_t(hi); }
        if (r > a) e.lo = int8_t(std::max<int>(e.lo, r));
        if (r < b) e.hi = int8_t(std::min<int>(e.hi, r));
        return r;
    }

    //  Exact value of a position, found with a series of yes/no searches, which
    //  is quicker than one wide search because the table remembers so much.
    template <class F> static int narrow(F search, int guess) {
        int lo = -20, hi = 20, g = guess;
        while (lo < hi) {
            int b = std::max(g, lo + 1);
            g = search(b - 1, b);
            if (g < b) hi = g; else lo = g;
        }
        return lo;
    }
    int solve(int leader) { return narrow([&](int a, int b) { return lead(leader, a, b); }, 5); }

    //  n cards are on the table; `onTable` holds them so touching cards are judged right.
    int trick(int n, int seat, int led, int best, int bestSeat, int pot, u32 onTable, int a, int b) {
        if (n == 4) {
            int p = teamOf(bestSeat) == 0 ? pot + 1 : 0;
            return p + lead(bestSeat, a - p, b - p);
        }
        ++nodes;
        if (stop && (nodes & 1023) == 0 && stop->load(std::memory_order_relaxed)) return 0;
        int mv[8], sc[8];
        u32 legal = legalPlays(h[seat], led);
        int m = distinct(legal, h[seat], h[0] | h[1] | h[2] | h[3] | onTable, mv);
        for (int i = 0; i < m; ++i) sc[i] = order(mv[i], n, seat, best, bestSeat, pot);
        bool mx = teamOf(seat) == 0;
        int val = mx ? -99 : 99;
        for (int i = 0; i < m; ++i) {
            int j = i;
            for (int k = i + 1; k < m; ++k) if (sc[k] > sc[j]) j = k;
            std::swap(mv[i], mv[j]); std::swap(sc[i], sc[j]);
            int c = mv[i];
            bool w = best < 0 || beats(c, best, trump);
            h[seat] &= ~bit(c);
            int r = trick(n + 1, (seat + 1) & 3, n ? led : suitOf(c), w ? c : best, w ? seat : bestSeat,
                pot + cardPoints(c), onTable | bit(c), a, b);
            h[seat] |= bit(c);
            if (mx) { val = std::max(val, r); a = std::max(a, val); }
            else { val = std::min(val, r); b = std::min(b, val); }
            if (a >= b) break;
        }
        return val;
    }
};

//  Quick guess at the points a side takes if `hand` leads with this trump. The
//  weights are a least-squares fit to solved random deals.
static const int NFEAT = 15;
static void features(u32 hand, int trump, float f[NFEAT]) {
    for (int i = 0; i < NFEAT; ++i) f[i] = 0;
    f[0] = 1;
    for (int s = 0; s < 4; ++s) {
        u32 m = (hand >> (s * 8)) & 0xFF;
        int n = bits(m);
        bool A = m & 0x80, K = m & 0x40, Q = m & 0x20, J = m & 0x10;
        if (s == trump) {
            f[1] = float(n); f[2] = A; f[3] = K; f[4] = Q; f[5] = J;
        }
        else {
            f[6] += A;
            f[7] += K && (A || n >= 2);
            f[8] += Q && ((A || K) ? n >= 2 : n >= 3);
            f[9] += n == 0; f[10] += n == 1;
            f[11] += (A || K) && n >= 4 ? float(n - 3) : 0.f;
        }
    }
    u32 hearts = (hand >> 8) & 0xFF, sp = hand & 0xFF;
    if (hand & bit(FIVE_HEARTS)) {
        f[12] = 1;
        f[13] = trump == HEARTS ? float(bits(hearts)) : (hearts & 0x80) ? 1.f : 0.f;
    }
    if (hand & bit(THREE_SPADES)) f[14] = bits(sp) >= 3 ? 1.f : 2.f;
}
static const float W_SUIT[NFEAT] = { 1.75f, 0.54f, 1.77f, 0.73f, 0.31f, 0.11f, 1.17f, 0.25f, 0.12f, 1.47f, 0.56f, -0.32f, 0.12f, 0.27f, 0.70f };
static const float W_NO[NFEAT] = { 2.85f, 0.00f, 0.00f, 0.00f, 0.00f, 0.00f, 1.75f, 0.61f, 0.15f, 0.29f, 0.20f, 0.38f, 0.67f, 0.33f, 0.68f };
static float estimate(u32 hand, int trump) {
    float f[NFEAT], s = 0;
    features(hand, trump, f);
    const float* w = trump == NOTRUMP ? W_NO : W_SUIT;
    for (int i = 0; i < NFEAT; ++i) s += f[i] * w[i];
    return s;
}
static int bestSuit(u32 hand, float* value = nullptr) {
    int b = 0; float bv = -99;
    for (int t = 0; t < 4; ++t) { float e = estimate(hand, t); if (e > bv) { bv = e; b = t; } }
    if (value) *value = bv;
    return b;
}
//  Passing piles cards up in both partners' hands, so a hand looks better than it
//  plays. This is how much to take off, measured on solved deals.
static float overrated(const Rules& r, bool noTrump) {
    static const float SUIT[] = { 0, 0.8f, 1.1f }, NO[] = { 0, 0.3f, 0.5f };
    return (noTrump ? NO : SUIT)[r.pass];
}
//  Rule-of-thumb bid, used by Easy and as the model of what other people bid.
static int plainBid(const View& v, int seat, u32 hand, const u8 bids[4]) {
    float suitV; bestSuit(hand, &suitV);
    suitV -= overrated(v.rules, false);
    float noV = estimate(hand, NOTRUMP) - overrated(v.rules, true);
    int high = 0;
    for (int i = 0; i < 4; ++i) if (bids[i] != BID_NONE) high = std::max<int>(high, bids[i]);
    bool dealer = seat == v.dealer;
    int pick = BID_PASS;
    for (int b = v.rules.minBid * 2; b <= 25; ++b) {
        if (dealer ? b < high : b <= high) continue;
        if ((bidNo(b) ? noV - 0.4f : suitV) >= float(bidPoints(b)) + 1.0f) { pick = b; if (dealer) break; }
        else if (pick && b > pick + 2) break;
    }
    if (pick == BID_PASS && dealer && high == 0) pick = v.rules.minBid * 2;
    return pick;
}

//  Rule-of-thumb pass, used by Easy and as the model of what other people pass.
//  Nobody has bid yet, so it treats its own best suit as the likely trump. The
//  weights come from playing out the bidding and solving random deals.
struct PassTaste { float trump, trumpRank, low, rank, king, ace, five, three, empty; };
static const PassTaste PASS_TASTE = { 0.0f, 0.0f, 0.0f, -0.2f, -1.0f, -2.0f, -3.0f, -1.0f, 1.5f };
static vector<u32> passChoices(u32 hand, int n) {
    vector<u32> out;
    for (int i = 0; i < 32; ++i) if (hand & bit(i)) {
        if (n == 1) out.push_back(bit(i));
        else for (int j = i + 1; j < 32; ++j) if (hand & bit(j)) out.push_back(bit(i) | bit(j));
    }
    return out;
}
static u32 plainPass(u32 hand, int n) {
    const PassTaste& w = PASS_TASTE; const int trump = bestSuit(hand);
    float best = -1e9f; u32 pick = 0;
    for (u32 g : passChoices(hand, n)) {
        float s = 0;
        for (int c = 0; c < 32; ++c) if (g & bit(c)) {
            int r = rankOf(c); bool t = suitOf(c) == trump;
            if (cardPoints(c)) s += (c == FIVE_HEARTS ? w.five : w.three) + (t ? w.trump : 0);
            else s += t ? w.trump + w.trumpRank * float(r) : w.low + w.rank * float(r) + (r == 7 ? w.ace : r == 6 ? w.king : 0);
        }
        s /= float(n);
        for (int u = 0; u < 4; ++u) if (u != trump && (hand & suitMask(u)) && !(hand & ~g & suitMask(u))) s += w.empty / float(n);
        if (s > best) { best = s; pick = g; }
    }
    return pick;
}
//  Lets everyone who hasn't bid yet bid by rule of thumb. Fills in w.bids and returns who ends up with the bid.
static int finishBidding(View& w, const u32 h[4], int& high) {
    for (int i = 1; i <= 4; ++i) { int s = (w.dealer + i) & 3; if (w.bids[s] == BID_NONE) w.bids[s] = u8(plainBid(w, s, h[s], w.bids)); }
    int who = w.dealer; high = 0;                                      // the last to hold the high bid wins
    for (int j = 1; j <= 4; ++j) { int s = (w.dealer + j) & 3; if (w.bids[s] && w.bids[s] >= high) { high = w.bids[s]; who = s; } }
    return who;
}

//  The extra numbers are what the coach explains its advice with.
struct Option { int value; double worth, points; };                  // worth: to the match; points: our side's, this hand
struct Tally {                                                       // points our side took in the imagined deals
    int n = 0, at[24] = {};
    void add(int p) { ++n; ++at[std::clamp(p + 5, 0, 23)]; }
    //  Real play ends up about a point short of perfect play; see prospect().
    double mean() const { double s = 0; for (int i = 0; i < 24; ++i) s += at[i] * (i - 5); return n ? s / n - 1 : 0; }
    double reach(int p) const {
        double s = 0;
        for (int i = 0; i < 24; ++i) s += at[i] * ((i - 5 >= p ? 0.25 : 0) + (i - 6 >= p ? 0.5 : 0) + (i - 7 >= p ? 0.25 : 0));
        return n ? s / n : 0;
    }
};
static const int ENOUGH = 12;                                        // fewer deals than this say too little
struct Decision { int value = 0; int worlds = 0; vector<Option> options; Tally tally[5]; };

//  What the cards played so far prove: who is out of what, and what is still hidden.
struct Known { int need[4]; bool out[4][4]; u32 unseen; u32 gone[4]; u32 mate; };     // mate: cards I passed that my partner still holds
static Known study(const View& v) {
    Known k{};
    u32 seen = v.hand;
    for (int s = 0; s < 4; ++s) k.need[s] = 8;
    for (auto& t : tricksOf(v)) for (int i = 0; i < t.n; ++i) {
        int s = (t.leader + i) & 3, c = t.card[i];
        seen |= bit(c); k.gone[s] |= bit(c); k.need[s]--;
        if (suitOf(c) != suitOf(t.card[0])) k.out[s][suitOf(t.card[0])] = true;
    }
    k.unseen = ~seen;
    k.need[v.me] = 0;
    k.mate = v.gave & ~seen;
    return k;
}

class Brain {
    Solver solver;
    std::mt19937_64 rng;

    static float sigmoid(float x) { return 1.f / (1.f + std::exp(-x)); }

    //  Chance team 0 wins the match from this score. The lead is compared with
    //  how much it can still swing in the hands that are left.
    static float matchChance(int s0, int s1, int target) {
        if (s0 >= target) return 1;
        if (s1 >= target) return 0;
        float left = float(std::max(3, target - std::max(s0, s1)));
        return sigmoid(1.7f * float(s0 - s1) / (9.5f * std::sqrt(left / 6.5f + 0.6f)));
    }
    //  Value to team `us` of a finished hand.
    static float worth(const View& v, int bid, int bidder, int pts0, int us) {
        int total = 10, pts[2] = { pts0, total - pts0 }, gain[2], sc[2] = { v.score[0], v.score[1] };
        int bt = teamOf(bidder);
        scoreHand(v.rules, bid, bt, pts, sc, v.target, gain);
        int target = v.rules.sixtyTwo && bidNo(bid) && gain[bt] > 0 ? 62 : v.target;
        int a = sc[0] + gain[0], b = sc[1] + gain[1];
        float w = a >= target && b >= target ? (bt == 0 ? 1.f : 0.f) : matchChance(a, b, target);
        w += 0.0015f * float(gain[0] - gain[1]);
        return us == 0 ? w : -w;
    }

    //  Value of a contract judged before play. With cards hidden, the bidding side
    //  ends up about a point short of what perfect play would get, give or take.
    static float prospect(const View& v, int bid, int bidder, int pts0, int us) {
        int d = teamOf(bidder) == 0 ? -1 : 1;
        return 0.25f * worth(v, bid, bidder, pts0, us) + 0.5f * worth(v, bid, bidder, pts0 + d, us) + 0.25f * worth(v, bid, bidder, pts0 + 2 * d, us);
    }

    //  Deal the unseen cards at random, respecting who is known to be out of a suit.
    bool dealUnseen(const View& v, const Known& k, u32 hands[4]) {
        const int pal = partner(v.me); const auto& out = k.out;
        int need[4] = { k.need[0], k.need[1], k.need[2], k.need[3] };
        need[pal] -= bits(k.mate);                               // the cards I passed are not a guess
        const u32 unseen = k.unseen & ~k.mate;
        int cards[32], n = 0;
        for (int c = 0; c < 32; ++c) if (unseen & bit(c)) cards[n++] = c;
        for (int attempt = 0; attempt < 60; ++attempt) {
            for (int i = n - 1; i > 0; --i) std::swap(cards[i], cards[rng() % u64(i + 1)]);
            auto options = [&](int c) { int o = 0; for (int s = 0; s < 4; ++s) o += s != v.me && need[s] && !out[s][suitOf(c)]; return o; };
            std::stable_sort(cards, cards + n, [&](int a, int b) { return options(a) < options(b); });
            int room[4] = { need[0], need[1], need[2], need[3] };
            u32 h[4] = {};
            bool ok = true;
            for (int i = 0; i < n && ok; ++i) {
                int total = 0;
                for (int s = 0; s < 4; ++s) if (s != v.me && !out[s][suitOf(cards[i])]) total += room[s];
                if (!total) { ok = false; break; }
                int r = int(rng() % u64(total));
                for (int s = 0; s < 4; ++s) {
                    if (s == v.me || out[s][suitOf(cards[i])]) continue;
                    if (r < room[s]) { h[s] |= bit(cards[i]); room[s]--; break; }
                    r -= room[s];
                }
            }
            if (ok) { for (int s = 0; s < 4; ++s) hands[s] = h[s]; hands[pal] |= k.mate; hands[v.me] = v.hand; return true; }
        }
        return false;
    }

    //  How well does this imagined deal explain the bidding?
    static float bidFit(const View& v, const u32 full[4]) {
        float w = 1; int high = 0;
        for (int i = 1; i <= 4; ++i) {
            int s = (v.dealer + i) & 3, b = v.bids[s];
            if (b == BID_NONE) break;
            if (s != v.me) {
                float sv; bestSuit(full[s], &sv);
                const float raw = sv; sv -= overrated(v.rules, false);
                float nv = estimate(full[s], NOTRUMP) - overrated(v.rules, true) - 0.4f;
                bool forced = s == v.dealer && high == 0 && b <= v.rules.minBid * 2;
                if (b == BID_PASS) {
                    int need = std::max<int>(v.rules.minBid, bidPoints(high) + (s == v.dealer || !bidNo(high) ? 0 : 1));
                    w *= sigmoid(1.5f * (float(need) + 0.7f - std::max(sv, nv)));
                }
                else if (!forced) {
                    w *= sigmoid(1.5f * ((bidNo(b) ? nv : sv) - float(bidPoints(b)) + 0.5f));
                }
                if (v.trump < 4 && s == v.bidder) w *= std::exp(1.2f * (estimate(full[s], v.trump) - raw));
            }
            high = std::max(high, b);
        }
        return w + 1e-6f;
    }

    //  Pick one believable deal out of several candidates.
    bool imagine(const View& v, const Known& k, u32 hands[4]) {
        const int TRY = 10;
        u32 cand[TRY][4]; float w[TRY]; float sum = 0; int n = 0;
        for (int i = 0; i < TRY; ++i) {
            if (!dealUnseen(v, k, cand[n])) continue;
            u32 full[4];
            for (int s = 0; s < 4; ++s) full[s] = cand[n][s] | k.gone[s];
            sum += w[n] = bidFit(v, full); ++n;
        }
        if (!n) return false;
        float r = std::uniform_real_distribution<float>(0, sum)(rng);
        int pick = 0;
        while (pick < n - 1 && r > w[pick]) r -= w[pick++];
        for (int s = 0; s < 4; ++s) hands[s] = cand[pick][s];
        return true;
    }

public:
    bool teach = false;                           // also work out the points for every trump, for the coach
    struct Limits { int worlds; double seconds; };
    static Limits limits(int level, bool bidding) { return level >= 2 ? Limits{ 160, 1.1 } : bidding ? Limits{ 20, 0.6 } : Limits{ 8, 0.3 }; }

    explicit Brain(u64 seed) : rng(seed) {}

    // ---- Easy: rules of thumb -------------------------------------------------
    int easyPlay(const View& v) {
        auto tricks = tricksOf(v);
        bool leading = !(v.nPlayed & 3);
        int led = leading ? -1 : suitOf(tricks.back().card[0]);
        u32 legal = legalPlays(v.hand, led);
        vector<int> m;
        for (int c = 0; c < 32; ++c) if (legal & bit(c)) m.push_back(c);
        if (m.size() == 1) return m[0];
        auto cheap = [&](int c) { return rankOf(c) + (suitOf(c) == v.trump ? 9 : 0) + (c == FIVE_HEARTS ? 40 : 0); };
        std::sort(m.begin(), m.end(), [&](int a, int b) { return cheap(a) < cheap(b); });
        if (leading) {
            for (int c : m) if (rankOf(c) == 7) return c;
            for (int c : m) if (c != THREE_SPADES) return c;
            return m[0];
        }
        const TrickInfo& t = tricks.back();
        int best = t.card[(t.winner - t.leader) & 3];
        bool mate = t.winner == partner(v.me), last = t.n == 3;
        bool five = legal & bit(FIVE_HEARTS), three = legal & bit(THREE_SPADES);
        if (mate) {
            if (five && (last || rankOf(best) == 7 || suitOf(best) == v.trump)) return FIVE_HEARTS;
            for (int c : m) if (c != THREE_SPADES && !beats(c, best, v.trump)) return c;
            return m[0];
        }
        if (t.points >= 1) for (int c : m) if (c != THREE_SPADES && beats(c, best, v.trump) && (last || rankOf(c) >= 5 || suitOf(c) == v.trump)) return c;
        if (three) return THREE_SPADES;
        return m[0];
    }

    // ---- Medium and Hard ------------------------------------------------------
    Decision choosePlay(const View& v, int level, const std::atomic<bool>* stop) {
        Decision d; d.value = easyPlay(v);
        bool leading = !(v.nPlayed & 3);
        auto tricks = tricksOf(v);
        int led = leading ? -1 : suitOf(tricks.back().card[0]);
        u32 legal = legalPlays(v.hand, led);
        if (level == 0 || bits(legal) == 1) return d;

        Known k = study(v);
        u32 onTable = 0; int pot = 0, best = -1, bestSeat = -1;
        if (!leading) {
            const TrickInfo& t = tricks.back();
            for (int i = 0; i < t.n; ++i) { onTable |= bit(t.card[i]); pot += cardPoints(t.card[i]); }
            bestSeat = t.winner; best = t.card[(t.winner - t.leader) & 3];
        }
        int mv[8];
        int m = Solver::distinct(legal, v.hand, v.hand | k.unseen | onTable, mv);
        if (m == 1) { d.value = cheapest(v, legal, mv[0], k.unseen | onTable); return d; }
        int pts[2]; pointsSoFar(v, pts);
        int us = teamOf(v.me);
        float value[24];
        for (int p = 0; p < 24; ++p) value[p] = worth(v, v.contract, v.bidder, p - 5, us);

        double sum[8] = {}, took[8] = {}; double t0 = now(); Limits L = limits(level, false);
        for (; d.worlds < L.worlds && (now() - t0 < L.seconds || d.worlds < 2) && !(stop && *stop); ++d.worlds) {
            u32 h[4];
            if (!imagine(v, k, h)) break;
            double add[8]; int end[8], guess = 5 - pts[0] / 2;
            for (int i = 0; i < m; ++i) {
                u32 g[4] = { h[0], h[1], h[2], h[3] };
                int c = mv[i]; g[v.me] &= ~bit(c);
                solver.set(g, v.trump, stop);
                bool w = best < 0 || beats(c, best, v.trump);
                int r = Solver::narrow([&](int a, int b) {
                    return solver.trick((v.nPlayed & 3) + 1, (v.me + 1) & 3, led < 0 ? suitOf(c) : led,
                        w ? c : best, w ? v.me : bestSeat, pot + cardPoints(c), onTable | bit(c), a, b);
                    }, guess);
                guess = r;
                add[i] = value[std::clamp(pts[0] + r + 5, 0, 23)];
                end[i] = us == 0 ? pts[0] + r : 10 - pts[0] - r;
            }
            if (stop && *stop) break;
            for (int i = 0; i < m; ++i) { sum[i] += add[i]; took[i] += end[i]; }
        }
        if (!d.worlds) return d;
        double bestV = -1e9; int bi = 0;
        for (int i = 0; i < m; ++i) {
            double s = sum[i] / d.worlds - 1e-5 * (rankOf(mv[i]) + (suitOf(mv[i]) == v.trump ? 4 : 0));
            if (s > bestV) { bestV = s; bi = i; }
            d.options.push_back({ cheapest(v, legal, mv[i], k.unseen | onTable), s, took[i] / d.worlds });
        }
        d.value = cheapest(v, legal, mv[bi], k.unseen | onTable);
        return d;
    }
    //  Touching cards are worth the same, so play the lowest of them.
    static int cheapest(const View& v, u32 legal, int c, u32 others) {
        if (cardPoints(c)) return c;
        int out = c;
        for (int x = c - 1; x >= 0 && suitOf(x) == suitOf(c); --x) {
            if (others & bit(x)) break;
            if ((v.hand & legal & bit(x)) && !cardPoints(x)) out = x;
        }
        return out;
    }

    Decision chooseTrump(const View& v, int level, const std::atomic<bool>* stop) {
        Decision d; d.value = bestSuit(v.hand);
        if (level == 0) return d;
        Known k = study(v);
        double sum[4] = {}, t0 = now(); Limits L = limits(level, true); if (teach) L.seconds = std::max(L.seconds, 2.5);
        for (; d.worlds < L.worlds && (now() - t0 < L.seconds || d.worlds < 2) && !(stop && *stop); ++d.worlds) {
            u32 h[4];
            if (!imagine(v, k, h)) break;
            for (int t = 0; t < 4; ++t) {
                solver.set(h, t, stop);
                int p = solver.solve(v.me);
                sum[t] += prospect(v, v.contract, v.me, p, teamOf(v.me));
                d.tally[t].add(teamOf(v.me) == 0 ? p : 10 - p);
            }
        }
        if (stop && *stop) return d;
        if (d.worlds) for (int t = 0; t < 4; ++t) if (sum[t] > sum[d.value] + 1e-9) d.value = t;
        if (d.worlds) for (int t = 0; t < 4; ++t) d.options.push_back({ t, sum[t] / d.worlds, d.tally[t].mean() });
        return d;
    }

    //  Try every set of cards: in each imagined deal the others pass and everyone
    //  bids by rule of thumb, then the hand is solved. Sets that keep doing badly are dropped.
    Decision choosePass(const View& v, int level, const std::atomic<bool>* stop) {
        Decision d; const int n = v.rules.pass, us = teamOf(v.me);
        d.value = int(plainPass(v.hand, n));
        if (level == 0) return d;
        struct Try { u32 cards; double sum, took; };
        vector<Try> tries;
        for (u32 g : passChoices(v.hand, n)) tries.push_back({ g, g == u32(d.value) ? 1e-6 : 0.0, 0 });
        auto better = [](const Try& a, const Try& b) { return a.sum > b.sum; };
        const Known k = study(v); const double t0 = now(); Limits L = level >= 2 ? Limits{ 160, 1.6 } : Limits{ 20, 0.6 }; if (teach) L.seconds = 2.5;
        while (d.worlds < L.worlds && (now() - t0 < L.seconds || d.worlds < 2) && !(stop && *stop)) {
            u32 h[4], g[4];
            if (!imagine(v, k, h)) break;
            for (int s = 0; s < 4; ++s) g[s] = plainPass(h[s], n);
            for (Try& x : tries) {
                u32 f[4]; g[v.me] = x.cards;
                for (int s = 0; s < 4; ++s) f[s] = (h[s] & ~g[s]) | g[partner(s)];
                View w = v; int high = 0; const int who = finishBidding(w, f, high);
                solver.set(f, bidNo(high) ? int(NOTRUMP) : bestSuit(f[who]), stop);
                int p = solver.solve(who);
                if (stop && *stop) return d;
                x.sum += prospect(v, high, who, p, us); x.took += us == 0 ? p : 10 - p;
            }
            ++d.worlds;
            const size_t keep = d.worlds == 2 ? 14 : d.worlds == 5 ? 7 : d.worlds == 12 ? 4 : tries.size();
            if (keep < tries.size()) { std::stable_sort(tries.begin(), tries.end(), better); tries.resize(keep); }
        }
        if (!d.worlds) return d;
        std::stable_sort(tries.begin(), tries.end(), better);
        d.value = int(tries[0].cards);
        for (const Try& x : tries) d.options.push_back({ int(x.cards), x.sum / d.worlds, x.took / d.worlds });
        return d;
    }

    //  Try every sensible bid: in each imagined deal the players after me bid by
    //  rule of thumb, then the final contract is solved.
    Decision chooseBid(const View& v, int level, const std::atomic<bool>* stop) {
        Decision d; d.value = plainBid(v, v.me, v.hand, v.bids);
        if (level == 0) return d;
        vector<int> cand;
        if (v.legalBid(BID_PASS)) cand.push_back(BID_PASS);
        for (int b = v.rules.minBid * 2, n = 0; b <= 25 && n < 6; ++b) if (v.legalBid(b)) { cand.push_back(b); ++n; }
        if (cand.size() == 1) { d.value = cand[0]; return d; }
        Known k = study(v);
        int us = teamOf(v.me);
        vector<std::array<double, 4>> suitSum(cand.size(), std::array<double, 4>{});   // my contract, by suit
        vector<double> rest(cand.size(), 0.0);                                         // everything else
        bool tryT[4]; float top; bestSuit(v.hand, &top);                               // skip hopeless trumps
        for (int t = 0; t < 4; ++t) tryT[t] = estimate(v.hand, t) > top - 1.6f;
        double t0 = now(); Limits L = limits(level, true); if (teach) L.seconds = std::max(L.seconds, 2.5);
        for (; d.worlds < L.worlds && (now() - t0 < L.seconds || d.worlds < 2) && !(stop && *stop); ++d.worlds) {
            u32 h[4];
            if (!imagine(v, k, h)) break;
            int memo[4][5];
            for (auto& r : memo) for (int& x : r) x = 99;
            auto solve = [&](int seat, int t) {
                if (memo[seat][t] == 99) { solver.set(h, t, stop); memo[seat][t] = solver.solve(seat); }
                return memo[seat][t];
                };
            for (size_t i = 0; i < cand.size(); ++i) {
                View w = v;
                w.bids[v.me] = u8(cand[i]);
                int high = 0; const int who = finishBidding(w, h, high);
                if (who == v.me && !bidNo(high)) for (int t = 0; t < 4; ++t) suitSum[i][size_t(t)] += tryT[t] ? prospect(v, high, who, solve(who, t), us) : -9;
                else rest[i] += prospect(v, high, who, solve(who, bidNo(high) ? NOTRUMP : bestSuit(h[who])), us);
            }
            if (teach) for (int t = 0; t < 5; ++t) if (t == NOTRUMP || tryT[t]) { int p = solve(v.me, t); d.tally[t].add(us == 0 ? p : 10 - p); }
        }
        if (!d.worlds || (stop && *stop) || (teach && d.worlds < ENOUGH)) return d;
        double bv = -1e9;
        for (size_t i = 0; i < cand.size(); ++i) {
            double s = rest[i] + *std::max_element(suitSum[i].begin(), suitSum[i].end());
            if (s > bv + 1e-9) { bv = s; d.value = cand[i]; }
        }
        return d;
    }

    Decision decide(const View& v, int level, const std::atomic<bool>* stop = nullptr) {
        if (v.phase == PH_BID)   return chooseBid(v, level, stop);
        if (v.phase == PH_TRUMP) return chooseTrump(v, level, stop);
        if (v.phase == PH_PASS)  return choosePass(v, level, stop);
        return choosePlay(v, level, stop);
    }
    Solver& exact() { return solver; }
};

// ============================================================================
//  2b. THE COACH  (tutorial mode)
// ============================================================================
//
//  Asks the Hard player what it would do with the cards you can see, then puts
//  the reasons into words. It gets the same View you do, so it can't peek, and
//  everything it states as certain has to follow from cards already seen.

static string num(int n);                         // in the drawing section

struct Advice {
    string head; vector<string> body;
    int value = -1;                               // the bid, suit or card to point at
    void say(const string& s) { if (!s.empty()) body.push_back(s); }
};

static string suitWord(int s) { string n = SUIT_NAME[s]; n.pop_back(); return n; }     // "club"
static string capital(string s) { s[0] = char(std::toupper(u8(s[0]))); return s; }
static string rankWord(int c) {
    static const char* const W[] = { "7", "8", "9", "10", "jack", "queen", "king", "ace" };
    return cardPoints(c) ? rankName(c) : W[rankOf(c)];
}
static string cardWord(int c) { return rankWord(c) + " of " + SUIT_NAME[suitOf(c)]; }
static string count(int n, const string& thing) { return std::to_string(n) + " " + thing + (n == 1 ? "" : "s"); }
static string bidWord(int b) { return std::to_string(bidPoints(b)) + (bidNo(b) ? " no trump" : ""); }

//  "5 clubs, including the ace and king"
static string holding(u32 hand, int s) {
    u32 m = hand & suitMask(s); int n = bits(m);
    if (n == 1) return "just the " + rankWord(lowBit(m));
    vector<string> top;
    for (int r = 7; r >= 5; --r) if (m & bit(s * 8 + r)) top.push_back(rankWord(s * 8 + r));
    string o = count(n, suitWord(s));
    if (top.empty()) return o + ", all low";
    o += ", including the ";
    for (size_t i = 0; i < top.size(); ++i) o += (i ? i + 1 == top.size() ? " and " : ", " : "") + top[i];
    return o;
}
static string oddsWord(double p) {
    int n = int(p * 10 + 0.5);
    return n <= 0 ? "almost never" : n >= 10 ? "almost every time" : "about " + count(n, "time") + " in 10";
}

static Advice adviseBid(const View& v, const Decision& d) {
    Advice o; o.value = d.value;
    const int b = d.value, high = v.highBid(), mate = partner(v.me);
    int holder = -1;
    for (int i = 1; i <= 4; ++i) { int s = (v.dealer + i) & 3; if (high && v.bids[s] == high) holder = s; }
    o.head = b == BID_PASS ? "Pass" : "Bid " + bidWord(b);
    int best = bestSuit(v.hand);
    for (int t = 0; t < 4; ++t) if (d.tally[t].n && (!d.tally[best].n || d.tally[t].mean() > d.tally[best].mean())) best = t;
    auto odds = [&](int bid) { const Tally& t = d.tally[bidNo(bid) ? int(NOTRUMP) : best]; return t.n >= ENOUGH ? t.reach(bidPoints(bid)) : -1.0; };
    auto about = [&](int t) { return "about " + count(std::clamp(int(d.tally[t].mean() + 0.5), 0, 12), "point"); };

    if (b != BID_PASS && bidNo(b)) {
        o.say("You have high cards to win tricks without a trump suit." + (d.tally[NOTRUMP].n >= ENOUGH ? " With no trump, your side should take " + about(NOTRUMP) + "." : ""));
    }
    else if (bits(v.hand & suitMask(best)) < 3) {
        o.say(string("You don't have a long suit to make trump.") + (d.tally[best].n >= ENOUGH ? " Even with your best one, " + string(SUIT_NAME[best]) + ", your side should take " + about(best) + "." : ""));
    }
    else {
        o.say("Your best suit for trump is " + string(SUIT_NAME[best]) + ": " + holding(v.hand, best) + "."
            + (d.tally[best].n >= ENOUGH ? " With that as trump, your side should take " + about(best) + "." : ""));
    }
    if (b == BID_PASS) {
        int low = 0;
        for (int x = v.rules.minBid * 2; x <= 25 && !low; ++x) if (v.legalBid(x)) low = x;
        double p = low ? odds(low) : -1;
        if (!low) o.say("Nobody can go higher than " + bidWord(high) + ".");
        else if (holder == mate) o.say(v.name[mate] + " is your partner and already has the bid. There's no need to take it over.");
        else if (p >= 0) {
            o.say("The lowest you can bid is " + bidWord(low) + ". You'd make that " + oddsWord(p) + (p < 0.55 ? ", and a miss costs you the whole bid." : ", but passing comes out slightly better."));
        }
        else o.say("That doesn't look strong enough to bid " + bidWord(low) + ".");
    }
    else {
        double p = odds(b);
        if (!high && v.me == v.dealer) o.say(string("Everyone passed, so as the dealer you have to bid.") + (b == v.rules.minBid * 2 ? " The lowest bid risks the least." : ""));
        else if (b == high) o.say("You're the dealer, so you can take the bid for the same amount.");
        if (holder == mate) o.say("This takes the bid over from " + v.name[mate] + ", your partner.");
        if (p >= 0.45) o.say("You'd make it " + oddsWord(p) + "." + (bidNo(b) ? " No trump counts double, made or missed." : ""));
        else if (p >= 0 && (high || v.me != v.dealer)) o.say("It's a gamble. You'd make it " + oddsWord(p) + ". " + (high && holder != mate ? "But letting the other side have " + bidWord(high) + " looks worse" + (bidNo(high) ? ", because no trump counts double." : ".") : holder == mate && bidNo(high) && !bidNo(b) ? v.name[mate] + "'s no trump bid looks shaky with your hand, and missing it would cost double." : "Passing looks worse still."));
        else if (p >= 0) o.say("You'd make it " + oddsWord(p) + ".");
    }
    return o;
}

//  "the king of clubs and the 8 of hearts"
static string cardList(u32 cards) {
    string o;
    for (int c = 31; c >= 0; --c) if (cards & bit(c)) o += (o.empty() ? "the " : " and the ") + cardWord(c);
    return o;
}
static Advice advisePass(const View& v, const Decision& d) {
    Advice o; o.value = d.value;
    const u32 cards = u32(d.value), left = v.hand & ~cards; const string pal = v.name[partner(v.me)];
    o.head = "Pass " + cardList(cards);
    int dull = 0, strong = 0;                                        // mentioned together, so nothing is said twice
    for (int c = 31; c >= 0; --c) if (cards & bit(c)) {
        const int s = suitOf(c);
        if (c == FIVE_HEARTS) o.say(pal + " looks more likely to bring the 5 of hearts home than you do.");
        else if (c == THREE_SPADES) o.say("You want the 3 of spades to land in the other side's trick, and " + pal + " looks more likely to manage that.");
        else if (rankOf(c) >= 4) ++strong;
        else if (left & suitMask(s)) ++dull;
        if (!(left & suitMask(s)) && lowBit(cards & suitMask(s)) == c)
            o.say("With no " + string(SUIT_NAME[s]) + " left, you could trump them later.");
    }
    if (strong) o.say(string(strong > 1 ? "Those high cards look" : "That high card looks") + " more useful in " + pal + "'s hand than in yours.");
    if (dull) o.say(dull > 1 ? "Neither card is likely to win a trick, so you won't miss them." : bits(cards) > 1 ? "The low card isn't likely to win a trick, so you won't miss it." : "It isn't likely to win a trick, so you won't miss it.");
    const int keep = bestSuit(left);
    if (bits(left & suitMask(keep)) >= 4) o.say("You keep " + count(bits(left & suitMask(keep)), suitWord(keep)) + ", which could make a good trump suit.");
    if (d.options.size() > 1 && d.options[0].worth - d.options[1].worth < 0.006) o.say("Close call: passing " + cardList(u32(d.options[1].value)) + " is about as good.");
    return o;
}

static Advice adviseTrump(const View& v, const Decision& d) {
    Advice o; o.value = d.value;
    o.head = "Choose " + string(SUIT_NAME[d.value]);
    o.say("You have " + holding(v.hand, d.value) + ". A trump beats any card of another suit, so you want plenty of them.");
    const Option* mine = nullptr, * next = nullptr;
    for (const Option& x : d.options) if (x.value == d.value) mine = &x; else if (!next || x.worth > next->worth) next = &x;
    if (mine) o.say("Your side should take about " + count(std::clamp(int(mine->points + 0.5), 0, 12), "point") + ". You need " + std::to_string(bidPoints(v.contract)) + ".");
    if (mine && next && mine->worth - next->worth < 0.008) o.say("Close call: " + string(SUIT_NAME[next->value]) + " would do about as well.");
    o.say("You also lead the first card.");
    return o;
}

//  Where the bid stands, in one line.
static string standing(const View& v) {
    int pts[2]; pointsSoFar(v, pts);
    int us = teamOf(v.me), bt = teamOf(v.bidder), need = bidPoints(v.contract), have = pts[bt];
    int left = 8; bool threeOut = true, fiveOut = true;               // what the unfinished tricks can still bring
    for (auto& t : tricksOf(v)) if (t.n == 4) { --left; for (int c : t.card) { threeOut &= c != THREE_SPADES; fiveOut &= c != FIVE_HEARTS; } }
    const bool reach = have + left + (fiveOut ? 5 : 0) >= need, counts = !v.rules.bidToGoOut || v.score[us] < v.target - 7;
    const string still = counts ? " Every point you take still counts for you." : " This close to the target, you only add points on your own side's bid.";
    if (bt == us) {
        if (!reach) return "Your side can't reach " + std::to_string(need) + " any more, but every trick you take keeps points from the other side.";
        if (have >= need) return "You have the " + std::to_string(need) + " you need." + (threeOut ? " Just watch out for the 3 of spades." : " Anything more is extra.");
        return "Your side needs " + count(need, "point") + " and has " + num(have) + " so far.";
    }
    if (!reach) return "The other side can't reach " + std::to_string(need) + " any more." + still;
    if (have >= need) return "The other side has the " + std::to_string(need) + " they need" + (threeOut ? ", unless you can make them take the 3 of spades." : "." + still);
    return "The other side needs " + count(need, "point") + " and has " + num(have) + " so far. Try to stop them.";
}

//  Can an opponent who plays after me beat card c? 1: with a higher card of its
//  suit, 2: by trumping it. Nothing here guesses; 0 means it can't happen.
static int threats(const View& v, const Known& k, int c, int led) {
    int out = 0;
    for (int i = (v.nPlayed & 3) + 1; i < 4; ++i) {
        int s = (v.me + i - (v.nPlayed & 3)) & 3;
        if (teamOf(s) == teamOf(v.me)) continue;
        for (int x = 0; x < 32; ++x) {
            if (!(k.unseen & bit(x)) || k.out[s][suitOf(x)] || (k.mate & bit(x)) || !beats(x, c, v.trump)) continue;
            if (suitOf(x) != suitOf(c)) out |= 2;
            else if (suitOf(c) == led || led != v.trump) out |= 1;
        }
    }
    return out;
}

//  Could my partner, playing after me, still beat card c?
static bool mateCould(const View& v, const Known& k, int c) {
    const int p = partner(v.me);
    for (int x = 0; x < 32; ++x) if ((k.unseen & bit(x)) && !k.out[p][suitOf(x)] && beats(x, c, v.trump)) return true;
    return false;
}

static string whyLead(const View& v, const Known& k, int c) {
    const int s = suitOf(c), t = threats(v, k, c, s); const string mate = v.name[partner(v.me)];
    const bool trumps = s == v.trump, fiveOut = k.unseen & bit(FIVE_HEARTS);
    if (c == THREE_SPADES) return t == 0 ? "The other side can't beat it, so your side takes the 3 points off. Even so, your other choices look worse."
        : "The 3 is the lowest spade, and it takes 3 points off whoever wins the trick. You're hoping that's the other side.";
    if (c == FIVE_HEARTS) return t == 0 ? "The other side can't beat it, so the 5 points are safe." : "It's risky, but it looks like the best way left to bring the 5 home.";
    string catch5 = s == HEARTS && fiveOut && !(t & 1) ? " It might catch the 5 of hearts, too." : "";
    if (t == 0) return "The other side can't beat it, so your side wins this trick." + catch5;
    if (t == 2) return "The other side has no higher " + suitWord(s) + ". Only a trump can beat it." + catch5;
    if (trumps) return "Leading trump makes the other side use theirs up, so they can't use them on your good cards later.";
    if (v.trump < 4 && bits(v.hand & suitMask(s)) == 1 && (v.hand & suitMask(v.trump)))
        return "It's your only " + suitWord(s) + ". Once it's gone, you can trump the next time " + SUIT_NAME[s] + " are led.";
    bool bigger = false;
    for (int x = 0; x < 32; ++x) if ((v.hand & bit(x)) && !cardPoints(x) && (rankOf(x) > rankOf(c) || (suitOf(x) == v.trump && !trumps))) bigger = true;
    if (rankOf(c) >= 5) return "It may lose to a higher " + suitWord(s) + ", but that pulls a big card out of someone's hand.";
    if (!mateCould(v, k, c)) return bigger ? "It may well lose, but it keeps your bigger cards for later." : "It may lose, but your other choices look worse.";
    return "It isn't a sure winner, but it gives " + mate + " a chance to win the trick" + (bigger ? " and keeps your bigger cards for later." : ".");
}

static string whyFollow(const View& v, const Known& k, const TrickInfo& t, u32 legal, int c) {
    const int led = suitOf(t.card[0]), best = t.card[(t.winner - t.leader) & 3];
    const bool mate = t.winner == partner(v.me), last = t.n == 3, wins = beats(c, best, v.trump);
    const string lead = v.name[t.winner], pal = v.name[partner(v.me)];
    const int pot = t.points + cardPoints(c);
    bool three = false, five = false;
    for (int i = 0; i < t.n; ++i) { three |= t.card[i] == THREE_SPADES; five |= t.card[i] == FIVE_HEARTS; }
    bool couldWin = false;
    for (int x = 0; x < 32; ++x) if ((legal & bit(x)) && beats(x, best, v.trump)) couldWin = true;

    if (wins) {
        int th = threats(v, k, c, led);
        string how = suitOf(c) != led ? "You have no " + string(SUIT_NAME[led]) + ", so you can trump this." : "It beats " + lead + "'s " + rankWord(best) + ".";
        if (three || c == THREE_SPADES) how += five || c == FIVE_HEARTS ? " The 3 of spades comes with it, but so does the 5 of hearts." : " The 3 of spades comes with it, but your other choices look worse.";
        if (last) {
            how += " You play last, so the trick is yours";
            return how + ((five || c == FIVE_HEARTS) && pot > 3 ? ", and the 5 of hearts with it." : ".");
        }
        if (five && !three) how += " The 5 of hearts is in this trick, so it's worth fighting for.";
        if (th == 0) return how + " The other side can't beat it.";
        if (th == 2) return how + " Only a trump can beat it now.";
        if (mate) return how + " " + pal + " was ahead, but this is harder for the other side to beat.";
        return how + " The other side could still go higher, but it makes them spend a better card.";
    }
    if (mate) {
        int th = last ? 0 : threats(v, k, best, led);
        if (c == FIVE_HEARTS) return th == 0 ? pal + " has this trick won. Put the 5 on it, and your side gets those 5 points." : pal + " is ahead. If that holds up, the 5 is worth 5 points to your side.";
        if (c == THREE_SPADES) return pal + " is ahead, so the 3 may cost your side 3 points. Even so, keeping it looks worse.";
        if (th == 0) return pal + " has this trick won, so you can save your better cards.";
        return pal + " is ahead with the " + cardWord(best) + ", so there's no need to spend a better card.";
    }
    if (c == THREE_SPADES) return lead + " is ahead. Drop the 3 here and the other side loses 3 points" + (last ? "." : " if they keep the trick.");
    if (c == FIVE_HEARTS) return "It hurts to give up the 5, but your other choices look worse from here.";
    if (three && !five) return "The 3 of spades is in this trick, so it costs points to win it. Let the other side have it.";
    if (!couldWin) {
        const string then = legal & bit(FIVE_HEARTS) ? "don't give them the 5 of hearts." : "give up as little as you can.";
        return (suitOf(best) != led ? lead + " trumped it with the " + cardWord(best) + ", so you can't win it. " + capital(then) : "You can't beat " + lead + "'s " + cardWord(best) + ", so " + then)
            + (t.n == 1 && mateCould(v, k, best) ? " " + pal + " plays after you and may still win it." : "");
    }
    return "You could win this, but it looks better to save that card for later.";
}

static Advice advisePlay(const View& v, const Decision& d) {
    Advice o; o.value = d.value;
    const int c = d.value; const bool leading = !(v.nPlayed & 3);
    const Known k = study(v); const auto tricks = tricksOf(v);
    const int led = leading ? -1 : suitOf(tricks.back().card[0]);
    const u32 legal = legalPlays(v.hand, led);
    o.head = (leading ? "Lead the " : "Play the ") + cardWord(c);
    if (bits(v.hand) == 1) o.say("It's your last card.");
    else if (bits(legal) == 1) o.say("It's your only " + suitWord(led) + ", and you have to follow suit.");
    else {
        if (v.handNo == 1) {                                         // spell the rules out on the first hand
            if (leading) o.say("You lead, so you can play any card.");
            else if (v.hand & suitMask(led)) o.say(capital(SUIT_NAME[led]) + " were led and you have some, so you have to play one.");
            else if (!beats(c, tricks.back().card[0], v.trump)) o.say("You have no " + string(SUIT_NAME[led]) + ", so you can play any card.");
        }
        o.say(leading ? whyLead(v, k, c) : whyFollow(v, k, tricks.back(), legal, c));
    }
    const Option* mine = nullptr, * next = nullptr;
    for (const Option& x : d.options) if (x.value == c) mine = &x; else if (!next || x.worth > next->worth) next = &x;
    if (mine && next) {
        double ahead = mine->points - next->points;
        if (mine->worth - next->worth < 0.006) o.say("Close call: the " + cardWord(next->value) + " is about as good.");
        else if (ahead >= 1.5) o.say("This one matters. It's worth about " + std::to_string(int(ahead + 0.5)) + " points more than your next best card.");
    }
    o.say(standing(v));
    return o;
}

static Advice advise(const View& v, const Decision& d) {
    return v.phase == PH_BID ? adviseBid(v, d) : v.phase == PH_TRUMP ? adviseTrump(v, d) : v.phase == PH_PASS ? advisePass(v, d) : advisePlay(v, d);
}

//  What just happened, for when it isn't your turn.
static Advice narrate(const View& v) {
    Advice o; const int us = teamOf(v.me);
    auto side = [&](int team) { return team == us ? string("your side") : string("the other side"); };
    auto name = [&](int s) { return s == v.me ? string("You") : v.name[s]; };
    auto their = [&](int s) { return s == v.me ? string("Your") : v.name[s] + "'s"; };
    if (v.phase == PH_BID) {
        int prev = (v.turn + 3) & 3, b = v.bids[prev];
        o.head = "The bidding";
        if (b == BID_NONE && v.got) o.say(v.name[partner(v.me)] + " passed you " + cardList(v.got) + ".");
        if (b == BID_NONE) o.say(v.name[v.turn] + " sits to the left of the dealer and bids first. Everyone gets one turn.");
        else if (b == BID_PASS) o.say(name(prev) + " passed.");
        else if (bidNo(b)) o.say(name(prev) + " bid " + bidName(b) + ". That's a promise to take " + std::to_string(bidPoints(b)) + " points with no trump suit. It beats a plain " + std::to_string(bidPoints(b)) + ", and it counts double.");
        else o.say(name(prev) + " bid " + bidName(b) + ". That's a promise that " + side(teamOf(prev)) + " will take at least " + count(bidPoints(b), "point") + ".");
    }
    else if (v.phase == PH_TRUMP) {
        o.head = v.name[v.turn] + " won the bid";
        o.say("The highest bidder names trump and leads the first card. " + v.name[v.turn] + " has to take " + std::to_string(bidPoints(v.contract)) + " points together with " + (partner(v.turn) == v.me ? "you" : v.name[partner(v.turn)]) + ".");
    }
    else if (v.phase == PH_PASS) {
        o.head = "Passing cards";
        o.say("Everyone gives their partner " + count(v.rules.pass, "card") + " face down. You'll see what " + v.name[partner(v.me)] + " gave you once everybody has passed. Then the bidding starts.");
    }
    else if (v.phase == PH_PLAY) {
        auto tr = tricksOf(v);
        o.head = v.name[v.turn] + "'s turn";
        if (!(v.nPlayed & 3)) {
            if (!v.nPlayed) o.say(v.name[v.turn] + " won the bid and leads the first card. " + (v.trump < 4 ? "Trump is " + string(SUIT_NAME[v.trump]) + "." : "There is no trump this hand."));
            else o.say(v.name[v.turn] + " won the last trick and leads the next one.");
        }
        else {
            const TrickInfo& t = tr.back(); int best = t.card[(t.winner - t.leader) & 3];
            o.say((t.winner == v.me ? string("You're") : v.name[t.winner] + " is") + " ahead with the " + cardWord(best) + ".");
        }
        o.say(standing(v));
    }
    else if (v.phase == PH_TRICK) {
        const TrickInfo t = tricksOf(v).back(); const int w = t.card[(t.winner - t.leader) & 3], led = suitOf(t.card[0]);
        o.head = teamOf(t.winner) == us ? "Your side wins it" : "They win it";
        if (suitOf(w) == led) o.say(their(t.winner) + " " + rankWord(w) + " was the highest " + suitWord(led) + (v.trump < 4 && led != v.trump ? ", and nobody trumped it." : "."));
        else o.say(capital(SUIT_NAME[led]) + " were led, but " + (t.winner == v.me ? string("your") : v.name[t.winner] + "'s") + " " + cardWord(w) + " is a trump, and trumps beat every other suit.");
        bool five = false, three = false;
        for (int x : t.card) { five |= x == FIVE_HEARTS; three |= x == THREE_SPADES; }
        if (five || three) o.say("The trick is 1 point" + string(five ? ", plus 5 for the 5 of hearts" : "") + (three ? ", minus 3 for the 3 of spades" : "") + ". That makes " + num(t.points) + ".");
        else o.say("That's 1 point.");
        o.say(standing(v));
    }
    else if (!v.history.empty()) {
        const HandResult& r = v.history.back(); const int bt = teamOf(r.bidder), ot = 1 - bt, need = bidPoints(r.bid); const bool made = r.gain[bt] > 0;
        o.head = "Keeping score";
        string S = bt == us ? "Your side" : "The other side";
        o.say(S + " bid " + bidWord(r.bid) + " and took " + num(r.pts[bt]) + ". " + (made ? "That makes the bid, so they score everything they took" : "That misses, so they lose the " + std::to_string(need) + " they bid") + (bidNo(r.bid) ? ", doubled for no trump." : "."));
        if (bt == us) { string& s = o.body.back(); for (const char* w : { "they score", "they took", "they lose", "they bid" }) { size_t i = s.find(w); if (i != string::npos) s.replace(i, 4, "you"); } }
        if (r.pts[ot] > 0 && r.gain[ot] == 0) o.say((ot == us ? "You took " : "They took ") + num(r.pts[ot]) + ", but this close to the target, points only count on your own side's bid.");
        else if (r.pts[ot] < 0) o.say((ot == us ? "You took " : "They took ") + num(r.pts[ot]) + ", and that comes off the score.");
        else if (r.pts[ot] == 0) o.say(ot == us ? "You took nothing, so your score stays the same." : "They took nothing, so their score stays the same.");
        else o.say((ot == us ? "You keep the " : "They keep the ") + num(r.pts[ot]) + (ot == us ? " you took." : " they took."));
        if (v.phase == PH_OVER) o.say("That's a whole game. Play again, or turn the coach off in the menu and try on your own.");
        else if (v.history.size() == 1) o.say("The deal moves one place to the left for the next hand.");
    }
    return o;
}

//  Runs the thinking in the background so the cards keep moving.
class Coach {
    Brain brain{ u64(std::random_device{}()) << 32 | 1 };
    std::future<Decision> job;
    std::atomic<bool> stop{ false };
    u32 jobSeq = 0, seq = 0; bool have = false;
    Advice ready;
public:
    const Advice* ask(const View& v) {                               // null until there is an answer
        if (job.valid()) {
            if (jobSeq != v.seq) stop = true;
            if (job.wait_for(std::chrono::seconds(0)) != std::future_status::ready) return nullptr;
            Decision d = job.get();
            if (!stop) { ready = advise(v, d); seq = v.seq; have = true; }
            stop = false;
        }
        if (have && seq == v.seq) return &ready;
        jobSeq = v.seq;
        job = std::async(std::launch::async, [this, v] { return brain.decide(v, 2, &stop); });
        return nullptr;
    }
    Coach() { brain.teach = true; }
    void forget() { stop = true; if (job.valid()) job.get(); stop = false; have = false; }
    ~Coach() { forget(); }
};

// ============================================================================
//  3. NETWORKING
// ============================================================================
//
//  The host runs the only real game. Everyone else, including the host's own
//  screen, sends requests ("bid 8", "play the queen") and gets back a View with
//  other people's cards left out. The host checks every request against the rules.
//
//  Messages are a 2-byte length, a type byte and little-endian fields.

#if defined(_WIN32)
typedef SOCKET sock_t;
static const sock_t NO_SOCK = INVALID_SOCKET;
static void closeSock(sock_t s) { closesocket(s); }
static bool wouldBlock() { int e = WSAGetLastError(); return e == WSAEWOULDBLOCK || e == WSAEINPROGRESS; }
static void setNonBlocking(sock_t s) { u_long on = 1; ioctlsocket(s, FIONBIO, &on); }
typedef int socklen_type;
#else
typedef int sock_t;
static const sock_t NO_SOCK = -1;
static void closeSock(sock_t s) { ::close(s); }
static bool wouldBlock() { return errno == EAGAIN || errno == EWOULDBLOCK || errno == EINPROGRESS || errno == EINTR; }
static void setNonBlocking(sock_t s) { fcntl(s, F_SETFL, fcntl(s, F_GETFL, 0) | O_NONBLOCK); }
typedef socklen_t socklen_type;
#endif
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

static const int DEFAULT_PORT = 5253;
static const int PORT_TRIES = 5;                 // the host takes the first free port of these
static const u32 MAGIC = 0x3553414Bu;
static const u8  PROTOCOL = 3;

static void netStart() {
#if defined(_WIN32)
    WSADATA d; WSAStartup(MAKEWORD(2, 2), &d);
#else
    std::signal(SIGPIPE, SIG_IGN);
#endif
}
static void setOption(sock_t s, int level, int name) {
    int on = 1; setsockopt(s, level, name, reinterpret_cast<const char*>(&on), sizeof on);
}

enum Msg : u8 {
    M_HELLO = 1, M_BID, M_TRUMP, M_PLAY, M_READY, M_CHAT, M_SIT, M_START, M_PONG, M_CONFIG, M_PASS,   // to the host
    M_WELCOME = 65, M_STATE, M_SAID, M_REJECT, M_PING                                           // from the host
};

struct Writer {
    string b;
    explicit Writer(u8 type) { w8(type); }
    Writer& w8(int v) { b += char(v); return *this; }
    Writer& w16(int v) { return w8(v & 255).w8((v >> 8) & 255); }
    Writer& w32(u32 v) { return w16(int(v & 0xFFFF)).w16(int(v >> 16)); }
    Writer& w64(u64 v) { return w32(u32(v)).w32(u32(v >> 32)); }
    Writer& str(const string& s) { size_t n = std::min<size_t>(s.size(), 255); w8(int(n)); b.append(s, 0, n); return *this; }
};
struct Reader {
    const string& b; size_t i = 0; bool ok = true;
    explicit Reader(const string& s) : b(s) {}
    u8  r8() { if (i >= b.size()) { ok = false; return 0; } return u8(b[i++]); }
    u16 r16() { u16 a = r8(); return u16(a | r8() << 8); }
    u32 r32() { u32 a = r16(); return a | u32(r16()) << 16; }
    u64 r64() { u64 a = r32(); return a | u64(r32()) << 32; }
    string str() { size_t n = r8(); if (i + n > b.size()) { ok = false; return ""; } string s = b.substr(i, n); i += n; return s; }
};

static string cleanText(const string& s, size_t maxLen) {
    string o;
    for (char c : s) if (c >= 32 && c < 127 && !(c == ' ' && (o.empty() || o.back() == ' '))) o += c;
    if (o.size() > maxLen) o.resize(maxLen);
    while (!o.empty() && o.back() == ' ') o.pop_back();
    return o;
}
static const size_t NAME_MAX_LEN = 12;

static string packView(const View& v) {
    Writer w(M_STATE);
    w.w8(v.phase).w32(v.seq).w8(v.me).w8(v.dealer).w8(v.turn);
    w.w8(v.rules.minBid).w8(v.rules.pass).w8((v.rules.sixtyTwo ? 1 : 0) | (v.rules.bidToGoOut ? 2 : 0));
    for (int i = 0; i < 4; ++i) w.w8(v.bids[i]).w8(v.kind[i]).w8((v.ready[i] ? 1 : 0) | (v.passed[i] ? 2 : 0)).str(v.name[i]);
    w.w8(v.contract).w8(v.bidder).w8(v.trump).w32(v.hand).w32(v.gave).w32(v.got).w8(v.firstLeader).w8(v.nPlayed);
    for (int i = 0; i < v.nPlayed; ++i) w.w8(v.played[i]);
    w.w16(v.score[0]).w16(v.score[1]).w16(v.target).w16(v.handNo).w8(v.winner).w8(v.level).w8(v.hostSeat).w16(v.port);
    size_t n = std::min<size_t>(v.history.size(), 120), from = v.history.size() - n;
    w.w8(int(n));
    for (size_t i = from; i < v.history.size(); ++i) {
        const HandResult& h = v.history[i];
        w.w8(h.bidder).w8(h.bid).w8(h.trump);
        for (int t = 0; t < 2; ++t) w.w8(u8(h.pts[t])).w16(h.gain[t]).w16(h.score[t]);
    }
    return w.b;
}
//  Rejects anything out of range, so a broken or hostile host cannot crash us.
static bool unpackView(Reader& r, View& v) {
    v = View();
    v.phase = r.r8(); v.seq = r.r32(); v.me = r.r8(); v.dealer = r.r8(); v.turn = r.r8();
    v.rules.minBid = r.r8(); v.rules.pass = r.r8(); u8 f = r.r8(); v.rules.sixtyTwo = f & 1; v.rules.bidToGoOut = f & 2;
    for (int i = 0; i < 4; ++i) {
        v.bids[i] = r.r8(); v.kind[i] = r.r8(); u8 g = r.r8(); v.ready[i] = g & 1; v.passed[i] = g & 2; v.name[i] = cleanText(r.str(), NAME_MAX_LEN);
        if (v.kind[i] > SEAT_AWAY || (v.bids[i] != BID_NONE && v.bids[i] > 25)) return false;
    }
    v.contract = r.r8(); v.bidder = r.r8(); v.trump = r.r8(); v.hand = r.r32(); v.gave = r.r32(); v.got = r.r32(); v.firstLeader = r.r8(); v.nPlayed = r.r8();
    if (v.nPlayed > 32) return false;
    u32 seen = v.hand;
    for (int i = 0; i < v.nPlayed; ++i) {
        u8 c = r.r8();
        if (c > 31 || (seen & bit(c))) return false;
        seen |= bit(c); v.played[i] = c;
    }
    v.score[0] = int16_t(r.r16()); v.score[1] = int16_t(r.r16()); v.target = int16_t(r.r16()); v.handNo = r.r16();
    v.winner = r.r8(); v.level = r.r8(); v.hostSeat = r.r8(); v.port = r.r16();
    int n = r.r8();
    for (int i = 0; i < n && r.ok; ++i) {
        HandResult h{};
        h.bidder = r.r8(); h.bid = r.r8(); h.trump = r.r8();
        for (int t = 0; t < 2; ++t) { h.pts[t] = int8_t(r.r8()); h.gain[t] = int16_t(r.r16()); h.score[t] = int16_t(r.r16()); }
        if (h.bidder > 3 || h.trump > NOTRUMP) return false;
        v.history.push_back(h);
    }
    return r.ok && v.phase <= PH_OVER && v.me < 4 && v.dealer < 4 && v.turn < 4 && v.bidder < 4 && v.firstLeader < 4
        && v.hostSeat < 4 && v.trump <= UNDECIDED && v.contract <= 25 && v.level <= 2
        && v.rules.minBid >= 5 && v.rules.minBid <= 7 && bits(v.hand) <= 8
        && v.rules.pass <= PASS_MAX && (v.phase != PH_PASS || v.rules.pass) && bits(v.gave) <= v.rules.pass && bits(v.got) <= v.rules.pass
        && !(v.gave & (v.phase == PH_PASS ? ~v.hand : v.hand | v.got))
        && (v.phase != PH_TRICK || (v.nPlayed && !(v.nPlayed & 3)))
        && (v.phase < PH_PLAY || v.trump <= NOTRUMP) && (v.phase < PH_HAND || !v.history.empty());
}

//  One end of a conversation: a TCP socket, or a direct link inside this program.
struct Conn {
    sock_t s = NO_SOCK;
    Conn* peer = nullptr;
    string in, out;
    bool   dead = false, isHost = false;
    int    seat = -1;
    double opened = now(), heard = now(), pinged = 0;
    double chatBudget = 5, chatAt = now();

    Conn() = default;
    Conn(const Conn&) = delete;
    Conn& operator=(const Conn&) = delete;
    ~Conn() { if (peer) { peer->dead = true; peer->peer = nullptr; } if (s != NO_SOCK) closeSock(s); }

    void send(const string& m) {
        string f; f += char(m.size() & 255); f += char(m.size() >> 8 & 255); f += m;
        if (peer) peer->in += f;
        else if (s != NO_SOCK) { out += f; if (out.size() > 256 * 1024) dead = true; }
    }
    void send(const Writer& w) { send(w.b); }
    void pump(size_t limit) {
        if (s == NO_SOCK || dead) return;
        char buf[4096];
        while (in.size() < limit * 4) {
            int n = int(recv(s, buf, sizeof buf, 0));
            if (n > 0) { in.append(buf, size_t(n)); heard = now(); continue; }
            if (n == 0 || !wouldBlock()) dead = true;
            break;
        }
        while (!out.empty()) {
            int n = int(::send(s, out.data(), int(std::min<size_t>(out.size(), 65536)), MSG_NOSIGNAL));
            if (n > 0) { out.erase(0, size_t(n)); continue; }
            if (n < 0 && !wouldBlock()) dead = true;
            break;
        }
    }
    bool next(string& m, size_t limit) {
        if (in.size() < 2) return false;
        size_t n = size_t(u8(in[0])) | size_t(u8(in[1])) << 8;
        if (n == 0 || n > limit) { dead = true; in.clear(); return false; }
        if (in.size() < n + 2) return false;
        m = in.substr(2, n); in.erase(0, n + 2);
        return true;
    }
};

static string myAddress() {                       // no data is sent; this only asks which route would be used
    string out = "this computer";
    sock_t s = socket(AF_INET, SOCK_DGRAM, 0);
    if (s == NO_SOCK) return out;
    sockaddr_in a{}; a.sin_family = AF_INET; a.sin_port = htons(53); inet_pton(AF_INET, "192.0.2.1", &a.sin_addr);
    sockaddr_in me{}; socklen_type len = sizeof me; char txt[64];
    if (connect(s, reinterpret_cast<sockaddr*>(&a), sizeof a) == 0 && getsockname(s, reinterpret_cast<sockaddr*>(&me), &len) == 0
        && inet_ntop(AF_INET, &me.sin_addr, txt, sizeof txt)) out = txt;
    closeSock(s);
    return out;
}

static const char* const AI_NAMES[] = { "Walter", "Olga", "Metro", "Stella", "Nestor", "Doris", "Elmer", "Mavis", "Orest", "Verna" };
static double PACE = 1.0;                         // the self-test sets this to 0

class Host {
    struct Seat { Kind kind = SEAT_AI; string name; Conn* conn = nullptr; u64 token = 0; };
    Seat seats[4];
    vector<std::unique_ptr<Conn>> conns;
    sock_t listener = NO_SOCK, beacon = NO_SOCK;
    Game game;
    Brain brain;
    std::future<Decision> thinking;
    std::atomic<bool> stopThinking{ false };
    u32 thinkSeq = 0; int thinkSeat = 0;
    double changed = now(), thinkTime = 1, trickTime = 1.5;
    u32 sentSeq = ~0u; bool dirty = true;
    int port_ = 0;

    static u64 seed() { std::random_device r; return u64(r()) << 32 ^ r() ^ u64(std::chrono::system_clock::now().time_since_epoch().count()); }

    string aiName() {
        for (;;) {
            string n = AI_NAMES[game.rng() % (sizeof AI_NAMES / sizeof * AI_NAMES)];
            if (!nameTaken(n, -1)) return n;
        }
    }
    bool nameTaken(const string& n, int except) const { for (int i = 0; i < 4; ++i) if (i != except && seats[i].name == n) return true; return false; }
    bool inGame() const { return game.v.phase != PH_LOBBY; }

    void seatPerson(Conn& c, int i, string name, u64 token) {
        Seat& s = seats[i];
        if (s.conn && s.conn != &c) { s.conn->seat = -1; s.conn->dead = true; }
        name = cleanText(name, NAME_MAX_LEN);
        if (name.empty()) name = "Player";
        string base = name.substr(0, NAME_MAX_LEN - 2);
        for (int k = 2; nameTaken(name, i); ++k) name = base + " " + std::to_string(k);
        s = Seat{ SEAT_HUMAN, name, &c, token };
        c.seat = i; dirty = true;
        c.send(Writer(M_WELCOME).w8(i).w64(token));
    }
    void hello(Conn& c, Reader& r) {
        u32 magic = r.r32(); u8 ver = r.r8(); string name = r.str(); u64 token = r.r64();
        if (c.seat >= 0) return;
        if (!r.ok || magic != MAGIC) { c.dead = true; return; }
        if (ver != PROTOCOL) { refuse(c, "That table runs a different version of the game."); return; }
        string clean = cleanText(name, NAME_MAX_LEN);
        int pick = -1;
        if (token) for (int i = 0; i < 4; ++i) if (seats[i].token == token && seats[i].kind != SEAT_AI) pick = i;
        if (pick < 0) for (int i = 0; i < 4; ++i) if (seats[i].kind == SEAT_AWAY && seats[i].name == clean) pick = i;
        if (pick < 0) for (int i : { 2, 1, 3, 0 }) if (seats[i].kind == SEAT_AI) { pick = i; break; }
        if (pick < 0) for (int i = 0; i < 4; ++i) if (seats[i].kind == SEAT_AWAY) { pick = i; break; }
        if (pick < 0) { refuse(c, "That table is full."); return; }
        seatPerson(c, pick, name, seed() | 1);
    }
    static void refuse(Conn& c, const string& why) { c.send(Writer(M_REJECT).str(why)); c.pump(512); c.dead = true; }

    void handle(Conn& c, const string& m) {
        Reader r(m);
        u8 type = r.r8();
        if (type == M_HELLO) { hello(c, r); return; }
        if (c.seat < 0) { c.dead = true; return; }
        switch (type) {
        case M_BID: { u32 q = r.r32(); int b = r.r8(); if (r.ok && q == game.v.seq) game.bid(c.seat, b); break; }
        case M_TRUMP: { u32 q = r.r32(); int s = r.r8(); if (r.ok && q == game.v.seq) game.chooseTrump(c.seat, s); break; }
        case M_PLAY: { u32 q = r.r32(); int k = r.r8(); if (r.ok && q == game.v.seq) game.play(c.seat, k); break; }
        case M_PASS: { u32 q = r.r32(), k = r.r32(); if (r.ok && q == game.v.seq && game.pass(c.seat, k)) dirty = true; break; }
        case M_READY: if (game.v.phase == PH_HAND && !game.v.ready[c.seat]) { game.v.ready[c.seat] = true; dirty = true; } break;
        case M_CHAT: {
            string t = cleanText(r.str(), 120);
            c.chatBudget = std::min(5.0, c.chatBudget + (now() - c.chatAt)); c.chatAt = now();
            if (!r.ok || t.empty() || c.chatBudget < 1) break;
            c.chatBudget -= 1;
            for (auto& o : conns) if (o->seat >= 0) o->send(Writer(M_SAID).w8(c.seat).str(t));
            break;
        }
        case M_SIT: {
            int to = r.r8();
            if (!r.ok || inGame() || to > 3 || seats[to].kind != SEAT_AI) break;
            std::swap(seats[to], seats[c.seat]);
            c.seat = to; dirty = true;
            break;
        }
        case M_CONFIG: {
            int mb = r.r8(), f = r.r8(), lv = r.r8(), ps = r.r8();
            if (!r.ok || !c.isHost || inGame() || mb < 5 || mb > 7 || lv > 2 || ps > PASS_MAX) break;
            game.v.rules.minBid = u8(mb); game.v.rules.pass = u8(ps); game.v.rules.sixtyTwo = f & 1; game.v.rules.bidToGoOut = f & 2; game.v.level = u8(lv);
            dirty = true;
            break;
        }
        case M_START: if (c.isHost && (game.v.phase == PH_LOBBY || game.v.phase == PH_OVER)) { game.start(); dirty = true; } break;
        case M_PONG: break;
        default: c.dead = true;
        }
    }

    void dropDead() {
        for (size_t i = 0; i < conns.size();) {
            Conn& c = *conns[i];
            if (!c.dead) { ++i; continue; }
            if (c.seat >= 0 && seats[c.seat].conn == &c) {
                Seat& s = seats[c.seat];
                s.conn = nullptr;
                if (inGame()) s.kind = SEAT_AWAY;
                else { s = Seat(); s.name = aiName(); }
                dirty = true;
            }
            conns.erase(conns.begin() + long(i));
        }
    }
    void answerBeacon() {
        if (beacon == NO_SOCK) return;
        for (int n = 0; n < 16; ++n) {
            char buf[64]; sockaddr_in from{}; socklen_type len = sizeof from;
            int got = int(recvfrom(beacon, buf, sizeof buf, 0, reinterpret_cast<sockaddr*>(&from), &len));
            if (got < 0) break;
            if (string(buf, size_t(got)) != "Three-Spot?") continue;
            int open = 0; for (auto& s : seats) open += s.kind != SEAT_HUMAN;
            Writer w('K'); w.w32(MAGIC).w8(PROTOCOL).w16(port_).w8(open).w8(inGame()).str(hostName());
            sendto(beacon, w.b.data(), int(w.b.size()), 0, reinterpret_cast<sockaddr*>(&from), len);
        }
    }
    string hostName() const { for (auto& s : seats) if (s.conn && s.conn->isHost) return s.name; return "Three-Spot"; }

    void runComputers() {
        View& v = game.v;
        int who = -1;                                              // the computer seat that has to decide something
        if (v.phase == PH_PASS) { for (int i = 0; i < 4; ++i) if (seats[i].kind != SEAT_HUMAN && !v.passed[i] && (who < 0 || i == thinkSeat)) who = i; }
        else if ((v.phase == PH_BID || v.phase == PH_TRUMP || v.phase == PH_PLAY) && seats[v.turn].kind != SEAT_HUMAN) who = v.turn;
        if (thinking.valid()) {
            if (who != thinkSeat || thinkSeq != v.seq) stopThinking = true;
            if (thinking.wait_for(std::chrono::seconds(0)) != std::future_status::ready) return;
            if (stopThinking) { thinking.get(); stopThinking = false; return; }
            const bool firstBid = v.phase == PH_BID && v.rules.pass && v.turn == ((v.dealer + 1) & 3);   // time to look at the new cards
            if (now() - changed < (v.phase == PH_PLAY ? 0.65 : firstBid ? 2.4 : 0.95) * thinkTime * PACE) return;
            int x = thinking.get().value;
            if (game.act(thinkSeat, x)) dirty = true;
            return;
        }
        if (who < 0) return;
        thinkSeq = v.seq; thinkSeat = who; stopThinking = false;
        View mine = game.viewFor(thinkSeat);                       // only what that seat may know
        int level = v.level;
        thinking = std::async(std::launch::async, [this, mine, level] { return brain.decide(mine, level, &stopThinking); });
    }

public:
    bool listening() const { return listener != NO_SOCK; }
    int  port() const { return port_; }
    const Game& peek() const { return game; }                      // for the self-test

    Host() : game(seed()), brain(seed()) { for (auto& s : seats) s.name = aiName(); }
    ~Host() {
        stopThinking = true;
        if (thinking.valid()) thinking.wait();
        if (listener != NO_SOCK) closeSock(listener);
        if (beacon != NO_SOCK) closeSock(beacon);
    }
    void configure(const Rules& r, int level) { game.v.rules = r; game.v.level = u8(level); dirty = true; }

    bool open(int wanted) {                                        // start listening for other players
        for (int p = wanted; p < wanted + PORT_TRIES && listener == NO_SOCK; ++p) {
            sock_t s = socket(AF_INET, SOCK_STREAM, 0);
            if (s == NO_SOCK) return false;
#if defined(_WIN32)
            setOption(s, SOL_SOCKET, SO_EXCLUSIVEADDRUSE);
#else
            setOption(s, SOL_SOCKET, SO_REUSEADDR);
#endif
            sockaddr_in a{}; a.sin_family = AF_INET; a.sin_addr.s_addr = htonl(INADDR_ANY); a.sin_port = htons(u16(p));
            if (bind(s, reinterpret_cast<sockaddr*>(&a), sizeof a) == 0 && ::listen(s, 8) == 0) { setNonBlocking(s); listener = s; port_ = p; }
            else closeSock(s);
        }
        if (listener == NO_SOCK) return false;
        beacon = socket(AF_INET, SOCK_DGRAM, 0);
        if (beacon != NO_SOCK) {
            sockaddr_in a{}; a.sin_family = AF_INET; a.sin_addr.s_addr = htonl(INADDR_ANY); a.sin_port = htons(u16(port_));
            setNonBlocking(beacon);
            if (bind(beacon, reinterpret_cast<sockaddr*>(&a), sizeof a) != 0) { closeSock(beacon); beacon = NO_SOCK; }
        }
        game.v.port = u16(port_);
        return true;
    }
    std::unique_ptr<Conn> attachLocal(const string& name) {        // the person sitting at this computer
        auto mine = std::make_unique<Conn>(); auto theirs = std::make_unique<Conn>();
        mine->peer = theirs.get(); theirs->peer = mine.get(); theirs->isHost = true;
        conns.push_back(std::move(theirs));
        seatPerson(*conns.back(), 0, name, seed() | 1);
        return mine;
    }
    void slowDown(bool on) { thinkTime = on ? 1.8 : 1; trickTime = on ? 6 : 1.5; }     // time to read what the coach says
    void moveOn() { if (game.v.phase == PH_TRICK) changed = now() - 60; }
    void begin() { if (game.v.phase == PH_LOBBY) { game.start(); dirty = true; } }

    void update() {
        double t = now();
        if (listener != NO_SOCK) for (int i = 0; i < 8; ++i) {
            sock_t s = accept(listener, nullptr, nullptr);
            if (s == NO_SOCK) break;
            if (conns.size() >= 12) { closeSock(s); continue; }
            setNonBlocking(s); setOption(s, IPPROTO_TCP, TCP_NODELAY);
            auto c = std::make_unique<Conn>(); c->s = s;
            conns.push_back(std::move(c));
        }
        answerBeacon();
        for (size_t i = 0; i < conns.size(); ++i) {
            Conn& c = *conns[i];
            c.pump(512);
            string m;
            for (int n = 0; n < 32 && !c.dead && c.next(m, 512); ++n) handle(c, m);
            if (c.s != NO_SOCK) {
                if (c.seat < 0 && t - c.opened > 6) c.dead = true;             // never introduced itself
                if (t - c.heard > 15) c.dead = true;                           // gone quiet
                if (c.seat >= 0 && t - c.pinged > 4) { c.pinged = t; c.send(Writer(M_PING)); }
            }
        }
        dropDead();
        runComputers();

        View& v = game.v;
        if (v.seq != sentSeq) { changed = t; }
        if (v.phase == PH_TRICK && t - changed > trickTime * PACE) { game.gatherTrick(); changed = t; }
        if (v.phase == PH_HAND) {
            int people = 0, waiting = 0;
            for (int i = 0; i < 4; ++i) if (seats[i].kind == SEAT_HUMAN) { ++people; waiting += !v.ready[i]; }
            if (people && (!waiting || (people > 1 && waiting < people && t - changed > 45))) { game.nextHand(); changed = t; }
        }
        if (v.seq != sentSeq || dirty) {
            for (int i = 0; i < 4; ++i) {
                v.name[i] = seats[i].name; v.kind[i] = seats[i].kind;
                if (seats[i].conn && seats[i].conn->isHost) v.hostSeat = u8(i);
            }
            for (auto& c : conns) if (c->seat >= 0) c->send(packView(game.viewFor(c->seat)));
            sentSeq = v.seq; dirty = false;
        }
        for (auto& c : conns) c->pump(512);
    }
};

//  Looks up and connects in the background so the window never freezes.
struct Dialer {
    struct Job { std::mutex m; bool done = false, abandoned = false; sock_t s = NO_SOCK; string error; };
    std::shared_ptr<Job> job;

    static void splitAddress(const string& text, string& host, int& port) {
        host = cleanText(text, 200); port = DEFAULT_PORT;
        size_t c = host.rfind(':');
        if (c != string::npos) { int p = atoi(host.c_str() + c + 1); if (p > 0 && p < 65536) port = p; host.resize(c); }
    }
    void start(const string& address) {
        cancel();
        job = std::make_shared<Job>();
        std::thread([j = job, address] {
            string host, error; int port; splitAddress(address, host, port);
            sock_t s = NO_SOCK;
            addrinfo hint{}, * list = nullptr; hint.ai_family = AF_INET; hint.ai_socktype = SOCK_STREAM;
            if (getaddrinfo(host.c_str(), std::to_string(port).c_str(), &hint, &list) != 0 || !list) error = "Can't find \"" + host + "\".";
            for (addrinfo* a = list; a && s == NO_SOCK; a = a->ai_next) {
                sock_t t = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
                if (t == NO_SOCK) continue;
                setNonBlocking(t);
                bool up = connect(t, a->ai_addr, socklen_type(a->ai_addrlen)) == 0;
                if (!up && wouldBlock()) {
                    fd_set w, e; FD_ZERO(&w); FD_ZERO(&e); FD_SET(t, &w); FD_SET(t, &e);
                    timeval tv{ 6, 0 };
                    int err = 1; socklen_type len = sizeof err;
                    if (select(int(t) + 1, nullptr, &w, &e, &tv) > 0) getsockopt(t, SOL_SOCKET, SO_ERROR, reinterpret_cast<char*>(&err), &len);
                    up = err == 0;
                }
                if (up) { setOption(t, IPPROTO_TCP, TCP_NODELAY); s = t; }
                else closeSock(t);
            }
            if (list) freeaddrinfo(list);
            if (s == NO_SOCK && error.empty()) error = "No table answered at " + host + ", port " + std::to_string(port) + ".";
            std::lock_guard<std::mutex> l(j->m);
            if (j->abandoned) { if (s != NO_SOCK) closeSock(s); }
            else { j->s = s; j->error = error; j->done = true; }
            }).detach();
    }
    void cancel() {
        if (!job) return;
        std::lock_guard<std::mutex> l(job->m);
        if (job->done) { if (job->s != NO_SOCK) closeSock(job->s); }
        else job->abandoned = true;
        job.reset();
    }
    bool poll(sock_t& s, string& error) {                          // true once there is an answer
        if (!job) return false;
        { std::lock_guard<std::mutex> l(job->m); if (!job->done) return false; s = job->s; error = job->error; }
        job.reset();
        return true;
    }
    ~Dialer() { cancel(); }
};

//  Finds tables on the local network by asking out loud every second or so.
struct Finder {
    struct Table { string address, host; int open; bool playing; double seen; };
    vector<Table> tables;
    sock_t s = NO_SOCK; double asked = -9;
    void start() { if (s == NO_SOCK) { s = socket(AF_INET, SOCK_DGRAM, 0); if (s != NO_SOCK) { setNonBlocking(s); setOption(s, SOL_SOCKET, SO_BROADCAST); } } asked = -9; }
    void stop() { if (s != NO_SOCK) closeSock(s); s = NO_SOCK; tables.clear(); }
    void update() {
        if (s == NO_SOCK) return;
        double t = now();
        if (t - asked > 1.2) {
            asked = t;
            for (const char* to : { "255.255.255.255", "127.0.0.1" }) for (int p = 0; p < PORT_TRIES; ++p) {
                sockaddr_in a{}; a.sin_family = AF_INET; a.sin_port = htons(u16(DEFAULT_PORT + p)); inet_pton(AF_INET, to, &a.sin_addr);
                sendto(s, "Three-Spot?", 7, 0, reinterpret_cast<sockaddr*>(&a), sizeof a);
            }
        }
        for (int i = 0; i < 32; ++i) {
            char buf[512]; sockaddr_in from{}; socklen_type len = sizeof from;
            int n = int(recvfrom(s, buf, sizeof buf, 0, reinterpret_cast<sockaddr*>(&from), &len));
            if (n <= 0) break;
            string b(buf, size_t(n)); Reader r(b);
            if (r.r8() != 'K' || r.r32() != MAGIC || r.r8() != PROTOCOL) continue;
            Table x; int port = r.r16(); x.open = r.r8(); x.playing = r.r8() != 0; x.host = cleanText(r.str(), NAME_MAX_LEN); x.seen = t;
            char ip[64] = ""; inet_ntop(AF_INET, &from.sin_addr, ip, sizeof ip);
            x.address = string(ip) + ":" + std::to_string(port);
            if (!r.ok) continue;
            bool merged = false;                                   // the same table can answer on two addresses
            for (auto& o : tables) if (o.address == x.address || (o.host == x.host && o.address.substr(o.address.find(':')) == x.address.substr(x.address.find(':')))) {
                if (o.address.compare(0, 4, "127.") == 0 || o.address == x.address) o = x; else o.seen = t;
                merged = true; break;
            }
            if (!merged && tables.size() < 20) tables.push_back(x);
        }
        tables.erase(std::remove_if(tables.begin(), tables.end(), [&](const Table& x) { return t - x.seen > 4; }), tables.end());
    }
    ~Finder() { stop(); }
};

//  What the screen talks to, whether the host is here or far away.
struct Client {
    struct Line { int seat; string who, text; double at; };
    std::unique_ptr<Conn> conn;
    View v; bool haveView = false;
    u64 token = 0; string lost;                                    // lost: why the connection ended
    std::deque<Line> chat;

    void attach(std::unique_ptr<Conn> c) { conn = std::move(c); haveView = false; lost.clear(); }
    void attachSocket(sock_t s, const string& name) {
        auto c = std::make_unique<Conn>(); c->s = s;
        attach(std::move(c));
        conn->send(Writer(M_HELLO).w32(MAGIC).w8(PROTOCOL).str(name).w64(token));
    }
    void close() { conn.reset(); haveView = false; chat.clear(); }
    bool update() {                                                // true when the view changed
        if (!conn) return false;
        bool fresh = false; string m;
        conn->pump(16384);
        while (conn && conn->next(m, 16384)) {
            Reader r(m);
            switch (r.r8()) {
            case M_WELCOME: r.r8(); token = r.r64(); break;
            case M_STATE: { View n; if (unpackView(r, n)) { v = n; haveView = fresh = true; } else { lost = "The table sent something this game can't read."; conn->dead = true; } break; }
            case M_SAID: { int s = r.r8() & 3; string t = cleanText(r.str(), 120); chat.push_back({ s, v.name[s], t, now() }); if (chat.size() > 40) chat.pop_front(); break; }
            case M_REJECT: lost = cleanText(r.str(), 120); conn->dead = true; break;
            case M_PING: conn->send(Writer(M_PONG)); break;
            default: break;
            }
        }
        conn->pump(16384);
        if (conn->s != NO_SOCK && now() - conn->heard > 15) conn->dead = true;
        if (conn->dead) { if (lost.empty()) lost = "The connection to the table was lost."; conn.reset(); }
        return fresh;
    }
    void bid(int b) { if (conn) conn->send(Writer(M_BID).w32(v.seq).w8(b)); }
    void trump(int s) { if (conn) conn->send(Writer(M_TRUMP).w32(v.seq).w8(s)); }
    void pass(u32 cards) { if (conn) conn->send(Writer(M_PASS).w32(v.seq).w32(cards)); }
    void play(int c) { if (conn) conn->send(Writer(M_PLAY).w32(v.seq).w8(c)); }
    void ready() { if (conn) conn->send(Writer(M_READY)); }
    void start() { if (conn) conn->send(Writer(M_START)); }
    void sit(int s) { if (conn) conn->send(Writer(M_SIT).w8(s)); }
    void say(const string& t) { if (conn) conn->send(Writer(M_CHAT).str(t)); }
    void config(const Rules& r, int level) { if (conn) conn->send(Writer(M_CONFIG).w8(r.minBid).w8((r.sixtyTwo ? 1 : 0) | (r.bidToGoOut ? 2 : 0)).w8(level).w8(r.pass)); }
};

// ============================================================================
//  4. DRAWING  (OpenGL 4.3)
// ============================================================================
//
//  Everything on screen is one instanced draw call: a list of shapes sits in a
//  shader storage buffer, and the fragment shader draws rounded boxes, letters
//  and cross-stitch from it. Letters come from a distance-field atlas that a
//  compute shader builds from the embedded font outlines when the game starts.

static const char* const FONT_SLAB =
"%9#%n%#'*a/k*G*|)S*|):/k#');(V);)|*c)|*c(V'8%#'*3,h)2,h)*/k*;/k#',3,h+2,h+*/k,;/k)L%#@.1.C-x-0.]-0.],8-h,8-M*c.=*c.="
")k-<)k-'(V,$(V,9)k*])k*G(V)D(V)Y)k(y)k(y*c)j*c*(,8);,8);-0*8-0*N.C+Q.C+;-0,u-0-..C#'*m*c,J*c,e,8++,8(E&#I-T*>Z})PYu("
"W+Z(P+Z'p*}'p*}(OWm(RVk(q)$)()7*L*6*E*1)_W|)M*})J*}+/Wg+;VR+o)),fVR-ZWe.E*}.J*}/0+Z/0+Z.JYW.FZH.+-9-u-D,S,E,L,8-<YH-"
"J+Z-O+Z,'YG+}Z>+aZ}*|#)*C,rWl,XX0,;*},4*}-NWl-D#),;*2Ye*QYB*s+Z*}+Z)KYe)W*~(#/*W+9W7+9VC,-(v,oVC-VW;.M*].MXr.MYe-Y,;"
",tYe,1Xo+9#)/G.C-++N*v(V)`(V,9+g.0.C#,*W,%Xh,%+>,sXh-b*Z-bWg-bW@-=)s,pW@,%#/.Q(L[1(LZ<)@,p*%Z<*i[5+a.W+a]m+a^`*l06**"
"^`)D]j(L#,.Q)7]c)7/9*)]c*u.U*u[a*u[9*Q-m*&[9)7*x&#L-E,g0;,g0;+c/G+c]K*d.,)p]+)X/2)X^#)X/z)i05(h^.(L.}(L[y(LZ}(i-))&Y"
"W(L+/(LWk(LVD)A(w*:VD*~W9+m*C,+WD-%)w-pWD._XE/u,%/uZA/u[H/&-{.=[H-RZ2,X+e,*Ym*}-E*;[B*o.,+c-E+c#-,g.8Z3.MYu.|+~.|Xw."
"|XV.;+--yXV-C+I,`Z3-I#,*`+RWU+-*,*OWU)wXC)M+N)MYE)M,=)XXi*H%9$#'*3,h)2,h)*/k*;/k&0$#0*a0T+g0TWB.4)u+VWB*;X:'a+g&S*_&"
"SW2'hVA*=(t+VVA,qW5/D&1$#0)Y&S(S&SWn(s*E+QWn,lVu/F(S0T)[0TW}/@Xo,j+F+QXo*7W{'e']$#5,j.W+T-x,j-<,A,X+6-@+<,+*L,+*R-@)"
"I,X({-<*5-x({.W)I/<*S.S*L/k+</k+5.S,A/<'T$#/(v+;(v,+*L,+*L-[+;-[+;,+,i,+,i+;+;+;+;)i*L)i*L+;%F$#'(b'T)@*)*N*))p'T&b$"
"#')++_+e+_+e*_)+*_%N$#')'(V)'*/*R*/*R(V'%$#',F05*.(V({(V+605)R%#2(|,+VI-&Vv.kX0/u+q/uZK/u[`.j]--(.a,3]-*ZZp(L+k(LX0("
"LVx)KVI++#/*=,5Wg+,X>)T+m)TZ1)TZl+'-C,8Zl-=Z5.m+m.mX=.mWg-:'J$#-(y)[*A)[*A.f(y.f(y/k+V/k+V)[,r)[,r(V(y(V(~$#A*)-d)*-"
"n)=/DW0/XX;/u+P/uYu/u[;.}-o.&[;-.Z-+QXT*/*L)[-')[-;*_.<*U.)(V)#(V(u)SW-*5Xj+cYw-1,N-oYw.<Y=.p+>.pXN.pWu.g*9.[(e$#L)>"
"/IW;/`XH/v+H/vYm/v[(/$-[..[(-XZN,d,@,K,@,GZ[,7[B+9-u*Y[B)TYo(K+;(KWX(KVK)L(y*;)x*XWJ*2X%)P+:)PYK)PZ#*:,V*fZ#+q*e+w*e"
",gY2,iYg-Y,=-xYg.q+6.qXL.qWs.h*7._*'-l)+-u)0%#..L+E.C*C-B*C-B(V,,(V,,*C(n*C(b+E+&/l-B/l-B+E#',,+E,,.g+^.g)s+E(b$#F-z"
"*i[G)TYv(K+B(KW`(KVP)L(~*;)}*XWO*1X,)P+=)PYK)PZ)*7,]*hZ)+XXv,(*d,(Wu,(WG,%)d,#)>,G)>/l-X/l-h-z,e-r,T.g*K.g*K-(X#-)X8"
"-)*v-)Y/-)ZS,d[G+d(y%#=.)*w[R)qZ8(L+X(LWY(LVI*L(|,#VI-(V{.oX5/u+m/uYu/uZ}/K-x.v-6.3Z0.p+i.pXH.pWk-_*=,H*=,0Ww,TXg-0,"
"&-0ZZ-0[R+i#/,m*rZ9+MYf,/+`,/XJ,/Wm+F*A*xWq*:XH)T+Z)TYc)TZ9*9(=$#,-m/3+2(V){(V,N.h)u.h)u-S(n-S(n/l-_/l(~&#;.2*I[[)PZ"
"+(L+S(LWo(LVH)H({*AVH+,WA+v*P,1WF,MVW-=).-}VW.oWw/u+U/uZ&/u[E.w-x.+[E-LZU,f,V,OZ],1[[+7#/,b-wZ..NYL.t+U.tXO.tWt.L*K."
")Wt-]Xg-(+t,mYc-$Z.-S#/,q*GZ=*xY8+U+/+qX3+]W^+(*4*YW^*)XC)M+U)MYX)MZ=)}(y%#=(}-JVJ.OWd/u+N/uZC/u[S-u.*,B[S+<Z})RYg(L"
"+9(LX'(LV{(v)/)K)q*1Wk)P+=)PYT)PZ1*c,i+y,i,3Z%+mY5+3+$+3WB+3VJ,X#/*9-NWc,tX6,5+G,5YR,5Z/,z,f-HZ+.*YT.m+L.mX9.mWc.+%`"
"%#')8+|)8-U*V-U*V+|#')8(V)8*/*V*/*V(V%d%#')@+|)@-U*^-U*^+|#'*T*))u'T(g'T)E*)'M$#*,H(e(r+N(r+q,G.`,G-S**+b,H)q)5%#')-"
",P)--@.4-@.4,P#')-*%)-*r.4*r.4*%'L$#*,d+N)1(e)1)q+O+b)2-S)2.`,d+q(5%#A)z-_(~-g)2/>W//YX9/t+;/tY_/tZv/'-M.@Zv-hZ8-'YF"
",XXe,1+;+rXe+P+j+P+j*gWJ*V)}+fWJ,9X),pXw-8YV-e,-.-YV.m+..mX@.mWh.a*,.T#'*>(V*>)|+f)|+f(V,}%#l+o-1Z,-_-[-_]'-_^*,g/^+"
"{/^)l^*)S^J)906)9_6)9_X*R1/+4_X,]^Z.:]&.y-c.yYK.yWD,u)w+)WD)fXN($Z7'5-i'5[i'5]~'P0&'p0K'-^B&i[s&@-Z&@Yi&@W^'LVE)S(x*"
"{VE,@WV.SYb/o-_/o]//o_6.~`X-/2/+Z`X*t`3)J_7(L/{(L]n(L[~)#.N)O[b)*Zs(L,n(LYg(LXb)*+8)sXb*PYH+/ZP+E-]+E[R+E.L+B.L+[[u,"
"9[Q,k-X,kZp,kZH,c,h,W,Q+j+Z+s#/.L*f[e*h[>*l-`*lZ_*lYz*O,Q*#Yz)@-7)@[,)@[s){.L*X*N%#50((V-=(V-=)[.%)[-`*Z*{*Z*W)[+F)["
"+F(V(_(V(_)[)@)[+P.f*K.f*K/k,i/k/D)[0()[#'-A+Q,F.$,@.$+@+Q)p&#7/(*a]Q)m[@(V,_(V)#(V)#)[)p)[)p.f)#.f)#/k,Z/k[)/k]8.q."
"l.)]8-Q[U,`-Q,U-Q,Q[f,F]Q+F#,-N-iZw.AZ:.f,>.f+).f+),h,7,hZ>,hZw-@#*-g*e[3+k,R+k+)+k+))[,C)[[3)[*2$#A/*)9]/(tZd(L,P(L"
"XE(LVB*O(u,*VB,}W+.gXc/u,P/uZq/u]//F/)/&/:-N.9-E.).EZq.m,N.mXu.mW`-F*6,0W`*rX|)T,Y)TZx)T.')q.7*x/8*o*l%#00#,4^L*W[R("
"V,D(V)#(V)#)[)p)[)p.f)#.f)#/k,=/k[V/k^L-k#*.b,3]..f,:.f+).f+))[,:)[].)[)W$#7.Q(V)#(V)#)[)p)[)p.f)#.f)#/k.J/k._-c-Y-Z"
"-E.f+).f+),f.9,f.9+a+)+a+))[-L)[-a*g.f*_);$#5.X-[-S-R->.f+).f+),H.5,H.5+D+)+D+))[,<)[,<(V)#(V)#)[)p)[)p.f)#.f)#/k.D/"
"k*]$#G/u+G/M+G/M(V.Q(V.F)H[P(}ZH(L,7(LX1(LVC*W(v,.VC-aX:/u,U/uZs/u]9/G/3/&/F-U.E-L.2.DZ|.m,S.mX{.mWa-J*7,0Wa*uXu)T,K"
")TZe)T[a*K.7+..7+G,c+G,c,L/u,L+K$#@0T(V-_(V-_)[.O)[.O+d+)+d+))[+u)[+u(V)#(V)#)[)p)[)p.f)#.f)#/k+u/k+u.f+).f+),h.O,h."
"O.f-_.f-_/k0T/k0T.f/e.f/e)[0T)[&l$#/+u(V)#(V)#)[)p)[)p.f)#.f)#/k+u/k+u.f+).f+))[+u)[(<$#7-N.f,i.f,i*TZ5)PY*(L*c(LW=("
"LVC)4(a)e)T*EW4)uWe)Y*X)YXS)YX|*-+S*S+S.f*4.f*4/k-N/k*D$#A/o(V,t(V,t)[-])[,)+e+)+e+))[+i)[+i(V)#(V)#)[)p)[)p.f)#.f)#"
"/k+l/k+l.f+).f+),f,*,f-X.f,s.f,s/k/c/k/c.f.t.f-%,B/')[/o)[)0$#1.C(V)#(V)#)[)p)[)p.f)#.f)#/k,0/k,0.f+).f+))[-=)[-R+-."
"W+%,x$#@2,.f14.f14)[2$)[2$(V/9(V/9)[/{)[/{-)/w-)-n))-:))+'-2+#-2+#)[+i)[+i(V)%(V)%)[)q)[)q.f(y.f(y/k*u/k-V*r-Z*r0//k"
"2,/k+D$#90X.f/h.f/h(V/&(U+&-V*~-V*~)[,')[,'(V)&(V)&)[)p)[)p.f(x.f(x/k*g/k.U+#.Y+#.Y.f-T.f-T/k0X/k*}%#/06,3^`*_[b(L,S"
"(LX9(LVB*_(u,1VB-gXB/u,V/u[c/u^`-d#/.t,0]A-D[+.m,U.mXp.mWa->*7,4Wa+-Xn)T,X)T[2)T]A+$)U%#4.t-O]A,=Zm+*,=+*+)+*+))[,7)"
"[,7(V)#(V)#)[)p)[)p.f)#.f)#/k,7/k[$/k]A.P#,-V-M[#.(ZA.f,*.f+).f+),.,*,.Z@,.[#,q+(%#306,3^`*d/>)^0)(q/>(*.L(z[&(L,S(L"
"X9(LVB*_(u,1VB-gXB/u,V/u[c/u^`-d#3.t,0]A-D[+.m,U.mXp.mWa->*7,4Wa+-Xn)T,X)TZ])T-^)k,M*~-7+i.L*R]A+1*#%#9/K(V-h(V,:+I+"
")+I+))[+w)[+w(V)#(V)#)[)p)[)p.f)#.f)#/k,6/k[#/k]B.`.u-_]B,x[W+u-L+a.U)[/K)[#,-X-[[%.7Z@.f,$.f+).f+),H,#,HZB,H[%-&)+$"
"#P.9*b[c)ZZ4(L+R(LX7(LVr(m)$)/)6*l*5*c*3)mW~)[XZ)R+J)RYR)RZE)x,x*UZE+7YG+b+@+mX9+vW5,8VR-$))-jVR.vX(/u+W/uYb/uZy/P-q"
"/2-w-_,x-V,o.PY{.aYB.m+Z.mXS.mWp.F*G-wWp-EXc,}+k,rYb,iZp,J[c+W*,$#3/J-J.D-B./.f,f.f,f)[-y)[-y(V*A(V*A)[+P)[+P.f*).f)"
"q-B(l-J)$/k/5/k*~$#>05.f/T.f/T+T]}*j]I)D[+(L,R(LXA(LW&*9)Y+I)Y.f(v.f(v/k+f/k+f.f*o.f*o+LX;*YY+)T,X)TZy)T[o*Y.F+T.F.f"
"-M.f-M/k05/k*M$#3/}.f/@.f,g(V+q(V);.f(X.f(X/k+J/k+J.f*].f,B*L,G*L.(.f-9.f-9/k/}/k-i$#@36.f2].f0`(V/h(V-}-_-x-_,6(V+="
"(V)5.f(X.f(X/k+A/k+A.f*S.f+j*Y+o*Y-:.f,].f,]/k/D/k/D.f.j.f05*T0:*T1G.f0Q.f0Q/k36/k*:$#@/f(V,z(V,z)[-Z)[,.+M*h)[+L)[+"
"L(V(](V(])[)G)[+P,;)M.f(k.f(k/k+R/k+R.f*v.f,8-)-P.f,u.f,u/k/X/k/X.f.s.f,s,=/))[/f)[*&$#9/R.f.r.f,d+D,d)[-w)[-w(V*@(V"
"*@)[+N)[+N+E)8.f(W.f(W/k+J/k+J.f*a.f,-,M,3,M-Y.f,l.f,l/k/R/k)P$#3.R(V(s(V(p)6,g.d,g.f*B.f**-N)&-W)</k.R/k.T/4*Z)^*Z)"
"[-M)[-e+%.j*w&9$#+)F%z)F1/+`1/+`0@*G0@*G&j+`&j+`%z'T$#')D05*S05,k(V+[(V&:$#+*}%z(d%z(d&j)|&j)|0@(d0@(d1/*}1/(0$#**e/"
"m+M/m-B,`,9,`++._*%,`(x,`(e$#')$'k-n'k-n&})$&}'u$#',].f,=.9*7/A*r0:(S%#K)E-3WE-LX8-_+D-_Y^-_Ze,m-;+{-;)eZe);-^);[3);"
"-u)@-v(`Z}(L-,(LYZ(L,*)K,*)MY>))XP(L*L(LWE(LVD)*(w)sVD*lWo+F+8+FXu+FYB+D,*+B,*+[YS,(Y6,j+0,jXD,jWz,d*@,Z*-+p)1+y#/,*"
"*T,**eYB*gXy*k+<*kX<*kWX*N*/*#WX)A*r)AXf)AYO)y)'%#:.>+2[h*-Z^(L,&(LX>(L*F)BWm)5Wg(c*;(V)+(VVZ(xVe)c);*();/=(S/=(S05*"
"L05*L,VX--#Xx-_,2-_ZV-_[h,C#0-)+)ZR+rYm,c+m,cX[,cWv+i*L+6*L*rWu*9X[)G+i)GYo)GZR*>(4$#;-Q*CZs)bYq(L+;(LW_(LV>)g(r*|V>"
",3Wc-_+E-_Y:-_Z0-J-/-2-B+j,F+a,6,PY9,c+C,cWU,c*,+%WU)H+F)HYi)H,Q*T)9%#8._(V,f(V,f)RYz)*Y-(L*~(LWM(LV@)k(s*zV@,$WG-_+"
",-_Y/-_Yz-2,f,j,f/=+_/=+_05-w05-w)N._)N#0,f*{,f+BZ1+{YJ,c+L,cX=,cWU+l*,+$WU*7X=)H+E)HYJ)HZ1*H(@%#8-X**Z{)JYm(L+C(LWd"
"(LV>)f(r*|V>,-WX-_+<-_Yi-_Z|,I-T+NZ}+1-N*m*,*mW_)H+K)HYM)HY{){,Y*;#*,@+TYm+}Y>,j+;,jX3,jW],(*-+T&e$#@+Q0@Y=0@Z#00,t/"
"v-+.],1.R+x/AY0/H+N/HX7/H*k.T*k-U,&-U,&,a*k,a*k)N+f)N+f(V(r(V(r)N)Z)N)Z,a(z,a(z-U)Z-U)Z.EW'/3X)0@)7%#A.],]-v,]-v(h[C"
"'VZ%&++;&+Wy&+VX&i(r'W)k()Wc''+=''YD''Z1'y,e(i,e)QYz),Y1(T+%(TWY(TV@)j(s*zV@,$WM-_+,-_Yb-_,e,j,e-U.]-U#0,e*y,e+BZ1+{"
"YL,c+N,cX=,cW]+l*3+%W]*8X=)P+D)PYK)PZ1*F)E$#A.m(V,.(V,.)N,s)N,s+JZ@,/Yk,f+t,fXk,fX/,$*a+Q*a)N+H)N+H(V(g(V(g)N)O)N)O/"
"=(g/=(g05*a05*a,fX]-_,A-_ZP-_[Q,k.(+r.()N.m)N&9%#')Z.X)Z/u*n/u*n.X#-+Y(V(x(V(x)N)a)N)a,](t,](t-U*q-U*q)N+Y)N%u%#')U."
"X)U/u*i/u*i.X#/*i([X5'5W+%{(H&*(E&uV;&uW$'I)W([)W,](a,](a-U*i-U)#$#>.J(V+y(V+y)N,R)N+N*e*a*e*a)N+7)N+7(V(g(V(g)N)O)N"
")O/=(c/=(c05*a05*a+W+S+W,H,]+h,]+h-U.3-U.3,]-V,],F+9-u)N.J)N&+$#-+K(V(j(V(j)N)R)N)R/=(f/=(f05*c05*c)N+K)N,b$#U2-(V/w"
"(V/w)N04)N04+J^^,/^/,f/8,f]+,f[U+x.++I.+)N.p)N.p(V,^(V,^)N,v)N,v+JZC,/Yq,f+{,fXo,fX;+y*n+J*n)N+h)N+h(V(t(V(t)N)])N)]"
",](u,](u-U*n-U*n,fXP-/Y;-_,F-_ZF-_[;-,.#,S[a-&]R-_/b-_^m-__o,k1F+r1F)N2-)N)R$#A.z(V,<(V,<)N-$)N-$+JZM,/Yz,f,',fXx,fX"
";+~*n+M*n)N+V)N+V(V(t(V(t)N)])N)],](q,](q-U*n-U*n,gXk-_,N-_Z]-_[_,k.5+r.5)N.z)N(j%#/.&+'[O)tZ#(L+F(LWb(LV=)o(q+#V=,+"
"WZ-`+L-`Z4-`[O,,#/,m+*Z9+tYO,f+J,fX8,fWS+o**+)WS*DX5)F+J)FYR)FZ9*A):%#9.Q+3[z*-Zo(L,6(LXX(L*_)7*_'.+^'.+^&4(e&4(e'.)"
"M'.)M,^(b,^(b-U*_-U*_,VX>-#Y--_,D-_Zi-_[z,C#0-;+(Ze+rY},c+|,cXn,cX.+k*`+2*_*kX+*1Xn)H+y)HZ$)HZe*=)(%#<.Z&4+f&4+f'.,e"
"'.,e)SYy)*Y/(L+#(LWQ(LV>)h(r*wV>+}WJ-_+.-_Yj-_,m,dZ;,wZB-B,y-U.+-U[L-.[C,<-v+r-v'..Z'.#0,e*{,e+AZ1+zYJ,c+J,cX9,cWU+l"
"*,+%WU*7X:)H+C)HYJ)HZ1*H'n$#;+x-]Ys-],r-C-)+l,0+b+{,TY3,_+X,_Xe,_X:,/*n+b*n)N+m)N+m(V(t(V(t)N)])N)],](q,](q-U*f-U*f,"
"[X>-&Xu-]($$#L-8*'Zb);YH(L*|(LWt(LVm(c(x(y),*7*&*/*%)PWb)HX1)B*v)BXm)BYO)`,&)}YO*=Xs*VW{*dW'*{VK+U(~,/VK-#Wi-_+'-_YM"
"-_,s-4,~+{,(+q+{,YX|,i+*,iX3,iWd,O*:,3Wd+sX>+]Y4+OZ*+7Zb*^'@$#9,v*%Z/(L+0(LWl(LVq)=)H*')H,a(a,a(a-U)H-U)H/+*Y/+*Y-U,"
"L-U,L,a*Y,a*Y*8X&)L+<)LXw)LYF)f,%*>)H$#<.l(V,o(V,o)GYk(M+3(MWw(MVt)@)K*9)K,^(c,^(c-U*]-U*]*bX))|XX)F+Z)FYZ)FZ:*1,o*c"
",o,^+y,^+y-U.$-U.$)N.l)N(k$#3.9,^-d,^+w(V+'(V)1,^(Z,^(Z-U+'-U+',^*K,^+V*,+]*,,V,^,#,^,#-U.9-U+N$#;0y,^0K,^/&(V.0(V,j"
"+q,e+q+I(V*W(V)/,^(_,^(_-U+3-U+3,^*H,^+2*8+8*8,R-U-9-U.b*;.h*;/C,^.Z,^.Z-U0y-U(s$#@.:(V+s(V+s)N,C)N+L*P*V)N*})N*}(V("
"h(V(h)N)K)N*t+%)C,^(k,^(k-U+6-U+6,^*h,^+X+^,N,^,&,^,&-U./-U./,^-[,^,3+/-f)N.:)N(n$#9.<,^-i,^,+(V+T'.,;'.,;&4)Z&4)Z'."
"*L'.*y(R)2,^(],^(]-U+*-U+*,^*L,^+Z)y+a)y,Z,^,&,^,&-U.<-U(9$#1-;(V(|(V(s)5+e,^)v,^)d+k(o+s(~-U-8-U-@,u*I)N,E)N,[*B-V*"
"7&9$#S)q+SW}+KXT*q++*SXT*1X()-WX'|*/'OWX&j*p&j+U&j+U%{*p%{WC%{VY&s)0'MVY(%W))8WT*;*+*YWT+#Vd+9)#+9(l+9(l+m)#+mVc+mWT"
",&*+,LWT,iW)-oVY/')0/^VY0<WF1/*p1/+U1/+U0@*p0@WX0@*//ZWX/-X(-zXT,s++,RXT,5W}+Z%a$#'*H0a*H'a)F'a)F0a&9$#S*R+WW;+`Ve,9"
");,WVe,yW4-}Wa/.*7/[Wa0A)S0A(n0A(n1/)S1/Wv1/X`07+6/^X`/)X3-rWe,o*;,QWe,+XU+q+D+q+W+q+W+=+D+=XV+=We+(*;*_We*BX3);X`('"
"+6'MX`&nWs%{)S%{(n%{(n&k)S&kWa&k*7'PWa'}W4)0Ve*7);*XVe*uW;+P)P$#8,x*[Yu*[Y/*~XJ+E*V+EWj+EW=+-)V*a(u+-W#,M*Y,MXN,MY1,"
"*Yt+d,w+dZb+d[1,%.#,Q.h,$[s+EZ|*[)d$#')-+V.c+V.c*i)-*i%F$#'(v-~)T0S*c0S*(-~%R$#'))+E)),x*T,x*T+E'}$#')-+;)-,+,|,+,|+"
";'5$#/)X)y(~*S**+[)#,c)Y-<*a,5+e-:,>,a+9+[,@*V+g){*`+%";

static const char* const FONT_SANS =
"%k#%b%#'*_08*O+;)=+;)-08#/*l)=X8(xWe(G)u(GV{(GVK(x(~)=VK)aV{*4)u*4We*4X8)a'b%#')C-7)008*R08*A-7#'+O-7+<08,_08,M-7(~%"
"#@.F-O-X-O-<+7-|+7-|*9-0*9,x(V+g(V+{*9*W*9*C(V)2(V)G*9(f*9(f+7)R+7)n-O)/-O)/.N)z.N*00&+B0&+..N,R.N,f0&-w0&-d.N.F.N#'"
",++7,G-O+#-O*d+7)$$#P,3(Q,3&m++&m++(LW-(T(h)L)Q*<Wi)S+F)SYK)SZ4*,,h*]Z4*zYy+EY@+d+<+tWT,8VP-<)'.,VP.wW[/~++0-++1h,31"
"h,30-Z30&[(/Z.#/8-<.JZD.iYV/)+_/)XX/)Wz.[*Q.4Wz-wX5-UXq-7,%-&ZW,c[`+a.6*d[`)qZY(b,F(#'/E0R0=/x+/(1*7(h#3,i.7Z5-_Yd,i"
"Xp,<*r,<Wj,<Vw,iVI-_(|.7VI.mVw/cWj02*r02Xp02Yd/cZ5.m#-*(.7WQ-jWs-2*r-2Y,-2+`.7Y,/<*r/<Ws/<WQ.c#31S*B_|)i_O(s^[(G/^(G"
"]U(G[b(s[3)i-g*B[3*w[b+m]U,</^,<^[,<_O+m_|*w#-.p*B]<)t]_)</^)<^t)<0K*B^t+G/^+G]_+G]<*m+=&#D.5.a[_.$Zr-',c,Y.H*}]6+k."
"~,e07,C^:+,/6*70R)'/E(G.H)AZq(G+{(GX](GWK(wVj)t)A*RVj+4WS,5*r,dWf-;W7.+)k.[W7/,Wf/wXe0H+}0HZ+0H[,/{[_/2#/+1.[XZ.<Xz-"
"g+v-CYn-_Z<.8,p.[Z<.~Yo/K+~/KY'/KXZ.~#-*n*XX:*(Y#)L,3)LZ()LZi)h-_*&+a+yXa+^X:*~%V$#')C-7)008*R08*A-7&Z$#3+u1IXR08Wj."
"%*A,LWj*tXR(`+u'O*}&sWd'tVs)=V@+6(s,LV@-bVs/ZWd1$*}2%&Z$#3+q,LY=+5Xg)=Wv's)g&s(p'OW+(`Wq*t*H,LWq.$W+07(p1I)g2%Wv1%Xg"
"/ZY=-c'y$#2-C.^+e.A,r-.+o,E+%-n*8,E)5--*A.B(d.^)+/n*X/-*F0l+a0l+N/-,z/o(g$#/,&.Q,&,m-c,m-c+b,&+b,&)}*n)}*n+b)2+b)2,m"
"*n,m*n.Q%a$#1*l)=X8)*X,(^*Q(=)k&_(w&_)E(VVK(n(~)>VK)bVz*4)t*4We*4X8)b'Q$#')/+N)/,Z,P,Z,P+N%a$#/*l)=X8(xWd(G)t(GV{(GV"
"K(x(~)=VK)aVz*4)t*4Wd*4X8)a(k$#',/1X-D1>*j'D)T'_)E%#/.I,=[r*HZP(G+g(GWs(GVQ*H)(,=VQ.2Ws02+g02ZP02[r.2#/*S,=W|*iXU)N+"
"g)NYn)NZG*h,z,=ZG-oYn/++g/+XU/+W|-n(#$#*,Q0&,Q(V+,(V+,.Z)K-Y(n.U+90&(^$#<-X.)[%-KZO,;Y6*q*U)b-h)b-Y(V(y(V(y)ZWm+'Y&,"
"KYV-J,--{YV.NX|/'+&/'X'/'WG.b)Y.:(f.zW-02+002YC02ZL/[[%.`(a$#M-Q.;Zz-YZ2,c,',RZ8,L[4+R-h*c[4*'ZT)#Y@(G+&(GVz(G([)N)H"
"*7W7)qW{)Q*{)QY#)QYf*3,<*iYf+HY'+{*y+{*C+{*R,|*w,|Xv,|YV-W,-.,YV.VX{/*+$/*X%/*W@.i)R.J(l/6W902+/02YA02ZH/`Zz.l)-$#2."
"G+D.G*;-P*;-P(V,,(V,,*;(x*;(x+9+,03,@/f*H+D,-+D,:-8-P-8-P+D(k$#B-K.}*^.}*^-.X^-H+j-HYp-HZn,o[D+g-w*~[D*7Za)'YH(G+.(G"
"Wo(GVb(y(j)L)X*5Wa)P++)PY2)PYu*;,L*~Yu,F+9,FXK,FW~,:*<,.);,.);0&-Z0&)-%#<.@+,[i*A[-)+Yz(G+i(GWo(GVQ*A)(,$VQ-:W9//X^0"
"2,.02ZP02-i/c-7.nZ1/-,0/-Xt/-X%-p*S,eX_-T,5-TZ8-T[5,|[i+s#/,t+*ZA+qYm,Q+r,QXx,QX9,+*T+gX#*SXW)L+i)LYi)LZA*A(*$#*-F0&"
"-F/&*[(I)@(p+w.y(i.y(i0&)>&#;.M*W[v){[6(|Y{(G+b(GX>(GW*({VI)y(|*UVI+p*G,KVe-');.5Ve.lWE/cXP02+e02Yp02Zz/f[Z.r.1.:[Z-"
"5,x,W[v+t#0*_.3X+-gX]-6+j-#+},xYr-4Z7-k,k.4Z7._Ya/2+e/2X`/2X+.`#/-$*WZM+*Yr+a+_+z+>,)Wq+Y*H*YWq*(XV)L+e)LYj)LZM*))'%"
"#8.2-;[[+hZd)mXn(_)n(<)R)=XJ)bYz*w,_+}YO+5+'+5Ww+5Vz+lVG,v(z-^VG.HW*/UX;02+U02Z:02[[.Z#.,e-#Z2.0Y]/-+U/-XK/-Wn.D*E-`"
"Wn,xXH,8+K,8Y^,8%a%#/*l)=X8(xWd(G)t(GV{(GVK(x(~)=VK)aVz*4)t*4Wd*4X8)a#/*l-9X8,tWd,C)t,CV{,CVK,t(~-9VK-]Vz.0)t.0Wd.0X"
"8-]%a%#1*l)=X8)*X,(^*Q(=)k&_(w&_)E(VVK(n(~)>VK)bVz*4)t*4We*4X8)b#/*l-9X8,tWd,C)t,CV{,CVK,t(~-9VK-]Vz.0)t.0Wd.0X8-](a"
"$#*->.p-j-k*5,:-j*i->)b)%+Y)%,w(a%#')2,l)2-x-]-x-],l#')2*U)2+b-]+b-]*U(a$#*)P.p-j,w-j+Y)P)b)%*i,X,:)%-k(8%#A-V.Z[#.1"
"Zc-SZ9-.,L,tYK,XX~,)+U+_+U+;*7+;*7+dWa,5W~,vXK-@+C-VY2-nYR.4,).PYR.rY$/;+//;Wl/;)f.T(m/:W60H+:0HYK0HZN/w[#/+#/+n)=Y:"
"(xXf(G*v(GW}(GWM(x*$)=WM)aW|*4*v*4Xf*4Y:)a.B%#Y39,%ac+(a0)R`+(]0x(]^h(]^%)>/N)j]d)<[v(`-t(`ZE(`YC*$+v+/YC,SZc.+.I.+]"
"n.+0:-[0:*n^d*._#)X0t)X_o)X`D*f1w,#`D-W^X/A.H/AZ_/AXv.<W},J*T+8W}*%Xt(6Z]'7.I'7]x'70W'[0x&Y^1&/.H&/Z=&/Wy'GV_)d)5+8V"
"_,dW|/(ZC0H.H0H^D0H`U/5ac-5#//%*C/%-$]2-0.G-0[:-0Z`,3-6+/Z`*C[))Z.()Z[t)Z]C*')O%#+-S(V-'*B*Q*B*%(V(Q(V*u08,d08/*(V#&"
"*l+L,h+L+j/-)n&#1.}*j]J)WZg(V+j(V)M(V)M08+N08]+08._.<]+-Z[;,h-7,][M,O]J+^#,*x/1*x-*+o-*Yt-*ZY-]-0.1ZY.eYq/1+[/1#,-L*"
"oZu+OZ*,(+y,(*x,(*x)`+k)`Z&)`Zu*0)@$#>.^/Y-u.fZ`/;,N/;Y(/;X%-u*X,IX%*|Y')W,N)WZE)W[*)u.&*4.f)A[k(xZY(G,I(GXr(GWA)AVO"
"+/)&,IVO-aWD/NXt0H,G0HZT0H[X0#*5%#,/<,K]f*>Z[(V+U(V)M(V)M08+C08ZX08]f.[#-*x//*x)`+_)`Z))`[3*s-g,K[3-SZ[.eYc//+Z//(u$"
"#/-w08-i/0*x/0*x-#-G-#-G+w*x+w*x)`-{)`-{(V)M(V)M08(K$#-)M(V)M08-m08-_/0*x/0*x,q-=,q-=+i*x+i*x(V*+$#A/#/Q.6.b[9/#ZS/="
",Z/=Y1/=X%-s*X,HX%*sXx)R,H)RZU)R-])n-]+n,N+n,@,v/),v/))0[;(G,J(GX7(GVO*K)&,HVO-`WJ/NY%0H,V0HZi0H[x/z*N$#/-`(V-`+~*x+"
"~*x(V)M(V)M08*x08*x-1-`-1-`08//08//(V&;$#'*x08*x(V)M(V)M08&N$#.+2)bX[(LWL'4(w&p(S'uVM(*V{(VW/)6)c)g)c08+208)n%#'*x08"
"*x(V)M(V)M08#)/808,X,i/L(V-d(V*~,`-_08(]$#)*x08*x)i.#)i-p(V)M(V)M08+c$#70g(V/>(V/,+j]L-P/#.Q/#.v-Z)G,6)G*f.wX4.3*h-m"
"X4,l*b+f*P(V))(V)b08+W08,y*r.7080/08*N$#3/.(V-7(V*Y.jX/-zX8,[*l+c*l(V)M(V)M08+@08-~*$[E*M[8+w-l,^-l08/.08*b%#3/i,H^5"
"+0]F)CZs(G,H(GXn(GW>)AVO+.)&,GVO-^W>/LXo0H,H0HZt0H]G/N^5-a#.*X,GX%)R,H)RZg)R[`*u.6,H[`-vZg/<,H/<X{/<X%-u)W%#..p-l]<,"
"RZ^+8+o+8*x+8*x(V)M(V)M08+f08Z_08]</$#+->-lZh/1+e/1*x/1*x,B+e,BYz,BZh,~*b%#901(B/9'0]''mZj(J,A(JXk(JW=)CVO+.)&,GVO-^"
"W>/LXo0H,H0HZt0H]G/N^5-a/i,H^5+*]:)N-|)%]+)%^/(a#.,H)RZg)R[`*u.6,H[`-vZg/<,H/<X{/<X%-u*X,GX%)R)l%#0+r+^*x+^*x(V)M(V)"
"M08+h08]808.l-}]8-6[O,6-8+v/9(V-V(V#,*x,c+p,cY},cZd->-:-}Zd.ZY{/2+e/2*x/2)7$#N.5/M-O.]ZR.|Yb/<+i/<Xa/<X$.m*W.EX$.*X;"
"-dXy-E,0-2Zf,n[s+i.J*h[s*([2(~Yr(G+R(GX*(GVc({(h)L)Q*=WG)wXC)S+O)SYV)SZB*.,u*aZB+#Z)+KYJ+k+E+|WY,CVQ-I)(.<VQ.wW2/sXD"
"0H+a0HYx0H[./y(u$#+.G08.8/),8/),8(V*i(V*i/)(c/)(c08*=$#6/(+)]Q*=[q)*ZU(G,4(GX:(GVl)q)C+))C08*n08*n+0X:*BXy)T,4)TZC)T"
"[%*B-X+0-X08/(08);$#*.s08,Y(V*q(V(Q08**08+h)r-E08,>$#01b080;(V.D(V-4.b+~(V*/(V(h08*508+3)f,K08-~08/7)f0=08)9$#/,T,d."
"n(V-3(V+_+d*.(V(V(V*k,_(g08*E08+a-X-%08.Y08)F$#,.{08,P+N,P(V+#(V+#+M(T08*108+k,a-H08(y$#-.)08.)/,*S)i.,)i-z(V(n(V(n)"
"b,J/))3/))308&Y$#++h1a+h0V*K0V*K(A+h(A+h'7)+'7)+1a(k$#'*i1X-D'_,.'D)T1>&Y$#++[1a+['7({'7({(A*;(A*;0W({0W({1a)-$#*,:1"
"w.D.I,x.I+Z0l*@.I(s.I*|1w(k$#'(d&m(d'z.4'z.4&m&X$#')N1a+m0<+G/V(u0V))%#A.5)D-v(IZq(MZ6(r,Z);Yh(oXq(G*q(GWI(GVG)G(z*5"
"VG+1Wk,2+],2,D,2,D,QYm-)Y<-S+:-SX(-S)d-6)E.3Ww.Z+Q.Z[5.Z-i,X-i*-[5)j[I)L#,,D*0,D+B+j+BWp+B*G*@Wp)uX:)J+7)JYG)J)]%#5."
"^+Q]**Y[R)3ZN(G,@(GY<(GXP(l*i)1*a(V)I(V)I0l*p0z*p-jXW.2YH.Z,M.ZZx.Z]*,|#/-0+QZY,[Y~-T,#-TXj-T*p,g*p*/XN)nY&)M+x)MYz)"
"MZY*L(@$#=-c-w-(-(Z5-<Y_-O+s-OW~-O*U+NW~*LXb)U+s)UY])UZ0)h-()|-c))Z>(G+l(GXG(GW0)/VO*R)&+LVO,FW0-nXG.Z+k.ZYm.ZZf.;)`"
"%#4.D0l.D(V-,(V-#)>Z2(tY@(G+A(GWc(GVT*()++PVT,GW--mX4.Z+M.ZYh.Z,y-|,y0z#0,y*7,y,wZ.-7YZ-T+n-TXc-TX&,S*Y+QX&*IX[)N+f)"
"NYU)NZ.)p),%#9.5+(*R+(X%*5Xk)N+{)NYl)NZO)f-J)~.$)3ZO(G+p(GWy(GVO*&)&+MVO,DW,-lX<.Z+_.ZZA.Z[b-&.8+^[b+S#*,o,'Z;-Y+b-Y"
"XZ-YX$,o*R+},o+}&r$#9+#/(+#.K,I.K,:-I+#-I+#(V)X(V)X-I(]-I(].K)X.K)X/*W%/wX,0z+_0zYs0z-20Z,i/_Yf/s+l/sXn/sXL/O(|%#].S"
"..[H-x,o-xZn-b[B,{-u,I[B+pZj*zYc*K+S*KXW*K*o*SX%*D*X*+X%)b+=)b,4)bZ<)b[9):[k(P.B($[k'.Z;&/+H&/Wo&/V`&VV2'D(f'}*#'}WL"
"'aWb'@X='/+J'/Yb'/ZC'T,v'wZC(9Yp([+v([+$([W]([Vk):)B)hVk*(W0*^*%*pVy+-VK+x(~,PVK-.W(.*X1.Z+J.ZYm.XZz.v.2/:#.*J,RWs+}"
"XJ+D+N+DYJ+DY{+|,R,SY{-^+L-^XI-^Ws-%)M$#6.6,n.6(V,l(V,l,YZ8--Ys-T,)-TY1-TXV-**p,`*p(V)I(V)I0k*p0x*p-gX~.Z,U.ZZj.Z[`-"
"_&/%#'*p.K*p(V)I(V)I.K#/+$0UXM03W{/c*-/cW2/cVa03)70UVa0wW21I*-1IW{1IXM0w&.%#/*o)*X;(6Wj'-Vr&L(b&0(7'3V,'FVY'jVq(K)H("
"~)H.K*o.K#/+#0UXL03Wz/c*,/cW1/cV`03)60UV`0wW11I*,1IWz1IXL0w(y%#'*p0z*p(V)I(V)I0l#).D.K,H+q.U(V,w(V*u+j,r.K&<$#0)D)v)"
"D0l*k0z*k)zX7)T+-)TXf)T+L)Y+h(YXh(G*m(GWW(GVm)3,L$#D15,n15(V/k(V/k,Y^7-T//-T]8-T[g-,.%,_.%(V,Z(V,Z,YZ'-T+{-TY'-TXU-,"
"*p,_*p(V)I(V)I.K*_.K*i-aXs.Z,M.ZZI.Z[1.*-t-[[b.+]T.Z/_.Z^m.Z__-^)M$#6.6,n.6(V,l(V,l,YZ8--Ys-T,)-TY0-TXV-**p,_*p(V)I("
"V)I.K*_.K*i-aXx.Z,U.ZZk.Z[`-`)P%#1.W+Q]$*X[C)2Z,(G+m(GWz(GVO*')&+QVO,JW0-oXH.Z+n.ZZV.Z]$,z#.*T+QW}*MX[)N+m)NYt)NZR*N"
"-)+QZR,TYt-S+n-SW}-S)]%#4.^+R]**Z[T)4ZO(G,@(GXo(G*p)&*p&=)I&/)I.K*`.K*g-eXS.1YI.Z,M.Z[$.Z]*,}#.-0+QZY,XZ&-T,&-TY.-TX"
"Q-,*p,g*p*+Xc)O+w)OZY)O)`%#3.D.K.D&/,y&=,y)7Yj(G+A(GWc(GVT*()++PVT,GW--mX4.Z+M.ZYp.Z-'-r-..K#0,y*7,y,wZ.-7YZ-T+o-TXc"
"-TX&,S*Y+QX&*IX[)N+f)NYU)NZ.)p'F$#3,v.R,`-/Yp-5,/-5Y(-5XM,M*p+c*p(V)I(V)I.K*_.K*k-<XK-wY8.Y,@.YZ*.Y(=$#J-D-v,m-)YP-U"
"+A-UXC-UWt-7*K,{Wt,iX*,PXZ,:+a,-Z)+rZ~+$-U*:Z~)FYW(G+)(GWl(GVZ(p(f)7)K*%W_)L+&)LX{)LYS)o,**1YS*IY@*eXj*z*h+-W=+DVL,8"
")#,uVL-FW$.1X'.Z+;.ZYv.Z'2$#:,k(pYw([Y0(G+>(GWt(HV})E)T*@)T-I([-I([.K)T.K)T/g*{/v*{.K,A.K,3-I*{-I*{*CXH)wXd)T+X)TYC)"
"T,<)h)I$#6.-(V,t(V,m)FYx(tY'(G+#(GW`(GVm)D)D*6)D.K*k.K*k*GX7)uXW)N+Q)NY])N,c*>,c.K.-.K(Z$#*./.K,7(V*S(V(X.K*..K+F)d,"
"a.K+1$#00Y.K/@(V-T(V,_-2+g(V)~(V(c.K*-.K*y)Z+{.K-I.K.C)Z/7.K(V$#/,3+d.0(V,Q(V+=*u*+(V(S(V*O+`(f.K*C.K+C,K,B.K-t.K(]$"
"#2,:(TYC'LWv&8)5&/)('2W*':Wk'XX5(-*y(V*L(V(X.K*+.K+E)Q,d.K.2.K'~$#--8.K-8-I*G)a-=)a-0(V(i(V(i)X+[-A)#-A)#.K&Y$#E+i0q"
"Xb0qX;0S*o0/*o-mX;-1Wk,X)n,KWk,>X;+f*o++*o(iX;(EXc('+i('+i'%XB'%WC'HVy(1)P(j)P*}Vy+NV[+r(h+r(h-%V[-%Vy-J)P-w)P0.Vy0h"
"WC1QXA1s+i1s'@$#'+E1U+E'H*('H*(1U&Y$#E+60.+6-wX`-JX}-%+|-%+|+rX}+rX`+N+6*}+6(jX`(1X9'HW:'%(z'%(z('Vv('WA(E)t(i)t++WA"
"+fWn,>*u,KWn,XWA-1)t-m)t0/WA0SVw0q(z0q(z1sW;1sX91QX`0h(X$#;+&+^X;+jW~+v*H+vWY+vW9+Z)]+A(p+fVw,}*Q,}X=,}Xm,j+`,XY@,LY"
"Z,@,@,@Z#,@ZD,Y-+,q-r,KZd+7,7+7Y@+7Xl+K(k$#'(q+N(q,Z.',Z.'+N%]$#1*f05X20%X(/_*N/B)h-o(z-o)H/TVP/k)'05VP0UV}1#)u1#Wc1"
"#X20U%a$#/*l+~X8+]Wd++)t++V{++VK+](~+~VK,EVz,u)t,uWd,uX8,E(a$#')2+b)2,n-],n-]+b(a$#/,e.,-S-=,6+~-S*_,e)p+I+4*))p):*_"
"*W+y):-=*).,+E,g";

struct Color { float r, g, b, a; };
static Color rgb(u32 hex, float a = 1) { return { float(hex >> 16 & 255) / 255, float(hex >> 8 & 255) / 255, float(hex & 255) / 255, a }; }
static const Color INK = rgb(0x231F1C), PAPER = rgb(0xF8F5EC), RED = rgb(0xA91D2C), CARD = rgb(0xFFFEFB), LINEN = rgb(0xB7AF96),
GREY = rgb(0x6A645A), GOLD = rgb(0xC98F1B), PIP_RED = rgb(0xC21A2B), PIP_BLACK = rgb(0x1D1A19), BLUE = rgb(0x1F4668);
static Color fade(Color c, float a) { c.a *= a; return c; }

enum Font { SLAB, SANS };
static const int GLYPHS = 100, SUIT_GLYPH = 200, CELL = 96, COLS = 16, ROWS = 13;
static const float CELL_EM = 1.4f, CELL_X = 0.15f, CELL_TOP = 1.1f;
static float advance_[SUIT_GLYPH];

static const char* const VERT = R"(#version 430 core
struct Shape { vec4 m; vec2 pos; vec2 size; vec4 c0; vec4 c1; vec4 p; vec4 uv; };
layout(std430, binding = 0) readonly buffer Shapes { Shape shapes[]; };
uniform vec2 uView; uniform float uScale;
out vec2 vAt; flat out int vId; flat out float vPx;
void main() {
    Shape s = shapes[gl_InstanceID];
    vPx = 1.0 / (uScale * max(length(s.m.zw), 1e-4));               // one pixel, in the shape's own units
    vec2 corner = vec2(gl_VertexID & 1, gl_VertexID >> 1) * 2.0 - 1.0;
    float pad = int(s.p.w) == 0 ? s.p.z + vPx * 1.5 : 0.0;
    vAt = corner * (s.size + pad);
    vId = gl_InstanceID;
    vec2 at = mat2(s.m.xy, s.m.zw) * vAt + s.pos;
    gl_Position = vec4(at.x / uView.x * 2.0 - 1.0, 1.0 - at.y / uView.y * 2.0, 0.0, 1.0);
})";

static const char* const FRAG = R"(#version 430 core
struct Shape { vec4 m; vec2 pos; vec2 size; vec4 c0; vec4 c1; vec4 p; vec4 uv; };
layout(std430, binding = 0) readonly buffer Shapes { Shape shapes[]; };
layout(binding = 0) uniform sampler2D uAtlas;
layout(binding = 1) uniform usampler2D uStitch;
in vec2 vAt; flat in int vId; flat in float vPx;
out vec4 color;
const vec3 THREAD[10] = vec3[10](vec3(0), vec3(.69,.11,.16), vec3(.13,.12,.12), vec3(.84,.60,.14), vec3(.15,.31,.50),
                               vec3(.95,.81,.69), vec3(.45,.27,.15), vec3(.97,.95,.90), vec3(.25,.43,.24), vec3(.77,.32,.30));
void main() {
    Shape s = shapes[vId];
    int kind = int(s.p.w);
    vec4 c = mix(s.c0, s.c1, clamp(vAt.y / max(s.size.y, 1e-3) * 0.5 + 0.5, 0.0, 1.0));
    if (kind == 0) {                                                 // rounded box, ring or soft shadow
        vec2 q = abs(vAt) - s.size + s.p.x;
        float d = length(max(q, 0.0)) + min(max(q.x, q.y), 0.0) - s.p.x;
        if (s.p.y > 0.0) d = abs(d + s.p.y * 0.5) - s.p.y * 0.5;
        if (s.p.z > 0.0) { float k = clamp(0.5 - d / (2.0 * s.p.z), 0.0, 1.0); c.a *= k * k * (3.0 - 2.0 * k); }
        else c.a *= clamp(0.5 - d / vPx, 0.0, 1.0);
    } else if (kind == 1) {                                          // letter
        vec2 t = s.uv.xy + (vAt / s.size * 0.5 + 0.5) * s.uv.zw;
        float d = texture(uAtlas, t).r * s.size.x * 2.0;
        c.a *= clamp(0.54 - d / vPx, 0.0, 1.0);
    } else {                                                         // cross-stitch
        vec2 q = s.uv.xy + clamp(vAt / s.size * 0.5 + 0.5, 0.0, 0.99999) * s.uv.zw;
        uint id = texelFetch(uStitch, ivec2(q), 0).r;
        if (id == 0u) discard;
        if (s.p.x > 0.5) id = id == 1u ? 4u : id == 4u ? 1u : id;     // black suits wear blue
        vec2 f = fract(q) - 0.5;
        float px = s.size.x * 2.0 / s.uv.z / vPx;                    // pixels per stitch
        float d1 = abs(f.x - f.y) * 0.7071, d2 = abs(f.x + f.y) * 0.7071;
        float a1 = clamp(0.5 - (d1 - 0.19) * px, 0.0, 1.0), a2 = clamp(0.5 - (d2 - 0.19) * px, 0.0, 1.0);
        float crisp = smoothstep(3.0, 6.0, px);
        vec3 th = THREAD[id] * (a2 > a1 ? 1.06 : 0.90);
        color = vec4(mix(THREAD[id], th, crisp), c.a * mix(0.93, max(a1, a2), crisp));
        return;
    }
    if (c.a <= 0.002) discard;
    color = c;
})";

static const char* const FULL_VERT = R"(#version 430 core
void main() { gl_Position = vec4(vec2(gl_VertexID & 1, gl_VertexID >> 1) * 4.0 - 1.0, 0.0, 1.0); })";

static const char* const LINEN_FRAG = R"(#version 430 core
uniform vec2 uPixels; uniform float uScale;
out vec4 color;
float hash(vec2 p) { p = fract(p * vec2(123.34, 456.21)); p += dot(p, p + 45.32); return fract(p.x * p.y); }
float noise(vec2 p) { vec2 i = floor(p), f = fract(p); f = f * f * (3.0 - 2.0 * f);
    return mix(mix(hash(i), hash(i + vec2(1, 0)), f.x), mix(hash(i + vec2(0, 1)), hash(i + vec2(1, 1)), f.x), f.y); }
void main() {
    vec2 p = gl_FragCoord.xy / uScale, c = (gl_FragCoord.xy / uPixels - vec2(0.5, 0.56)) * vec2(1.0, 0.9);
    float T = max(3.0, 3.0 / uScale);                                // thread spacing
    vec2 g = p / T, id = floor(g), f = fract(g) - 0.5;
    bool over = mod(id.x + id.y, 2.0) < 1.0;
    float warp = hash(vec2(id.x, 7.0)) * 0.6 + noise(vec2(id.x * 3.1, p.y * 0.05)) * 0.6;
    float weft = hash(vec2(3.0, id.y)) * 0.6 + noise(vec2(p.x * 0.05, id.y * 3.7)) * 0.6;
    float t = over ? warp : weft, ridge = over ? f.x : f.y;
    float shade = 0.955 + (t - 0.6) * 0.085 - ridge * ridge * 0.30;
    shade *= 1.05 - dot(c, c) * 0.62;
    color = vec4(vec3(0.745, 0.712, 0.612) * shade, 1.0);
})";

static const char* const COPY_FRAG = R"(#version 430 core
layout(binding = 2) uniform sampler2D uBack; out vec4 color;
void main() { color = vec4(texelFetch(uBack, ivec2(gl_FragCoord.xy), 0).rgb, 1.0); })";

//  Distance from each atlas texel to the glyph outline. Outlines arrive as
//  straight pieces; a piece with x > 1e5 closes one part of a glyph.
static const char* const GLYPH_COMP = R"(#version 430 core
layout(local_size_x = 8, local_size_y = 8) in;
layout(r16f, binding = 0) uniform writeonly image2D uOut;
layout(std430, binding = 1) readonly buffer Lines { vec4 lines[]; };
layout(std430, binding = 2) readonly buffer Spans { uvec2 spans[]; };
uniform int uCell, uCols; uniform vec3 uBox;                         // em per cell, left, top
void main() {
    ivec2 px = ivec2(gl_GlobalInvocationID.xy), cell = px / uCell;
    uint g = uint(cell.y * uCols + cell.x);
    float best = 1e9;
    if (g < uint(spans.length())) {
        vec2 f = (vec2(px - cell * uCell) + 0.5) / float(uCell) * uBox.x, p = vec2(f.x - uBox.y, uBox.z - f.y);
        float d = 1e9; int wind = 0;
        for (uint i = spans[g].x; i < spans[g].x + spans[g].y; ++i) {
            vec2 a = lines[i].xy, b = lines[i].zw;
            if (a.x > 1e5) { best = min(best, wind != 0 ? -sqrt(d) : sqrt(d)); d = 1e9; wind = 0; continue; }
            vec2 e = b - a, w = p - a, n = w - e * clamp(dot(w, e) / max(dot(e, e), 1e-12), 0.0, 1.0);
            d = min(d, dot(n, n));
            float side = e.x * w.y - e.y * w.x;
            if (a.y <= p.y) { if (b.y > p.y && side > 0.0) ++wind; } else if (b.y <= p.y && side < 0.0) --wind;
        }
    }
    imageStore(uOut, px, vec4(min(best, 1.0) / uBox.x));
})";

static void fail(const string& why) {
    std::fprintf(stderr, "Three-Spot: %s\n", why.c_str());
#if defined(_WIN32)
    MessageBoxA(nullptr, why.c_str(), "Three-Spot", MB_OK | MB_ICONERROR);
#endif
    std::exit(1);
}
static GLuint program(std::initializer_list<std::pair<GLenum, const char*>> parts) {
    GLuint p = glCreateProgram(); GLint ok; char log[2048] = "";
    for (auto& [type, src] : parts) {
        GLuint s = glCreateShader(type);
        glShaderSource(s, 1, &src, nullptr); glCompileShader(s);
        glGetShaderiv(s, GL_COMPILE_STATUS, &ok);
        if (!ok) { glGetShaderInfoLog(s, sizeof log, nullptr, log); fail(string("shader error:\n") + log); }
        glAttachShader(p, s); glDeleteShader(s);
    }
    glLinkProgram(p); glGetProgramiv(p, GL_LINK_STATUS, &ok);
    if (!ok) { glGetProgramInfoLog(p, sizeof log, nullptr, log); fail(string("shader link error:\n") + log); }
    return p;
}

// ---- glyph outlines ---------------------------------------------------------
struct V2 { float x, y; };
struct Outliner {
    vector<std::array<float, 4>> lines; vector<std::array<u32, 2>> spans;
    V2 at{ 0, 0 }, first{ 0, 0 }; size_t begun = 0;
    void glyph() { begun = lines.size(); }
    void move(V2 p) { at = first = p; }
    void line(V2 p) { if (p.x != at.x || p.y != at.y) lines.push_back({ at.x, at.y, p.x, p.y }); at = p; }
    void quad(V2 c, V2 p) {
        V2 a = at; float bend = std::hypot(a.x - 2 * c.x + p.x, a.y - 2 * c.y + p.y);
        int n = std::clamp(int(std::sqrt(bend * 220)) + 1, 1, 12);
        for (int i = 1; i <= n; ++i) { float t = float(i) / float(n), u = 1 - t; line({ u * u * a.x + 2 * u * t * c.x + t * t * p.x, u * u * a.y + 2 * u * t * c.y + t * t * p.y }); }
    }
    void cubic(V2 c, V2 d, V2 p) {
        V2 a = at;
        for (int i = 1; i <= 16; ++i) {
            float t = float(i) / 16, u = 1 - t;
            line({ u * u * u * a.x + 3 * u * u * t * c.x + 3 * u * t * t * d.x + t * t * t * p.x, u * u * u * a.y + 3 * u * u * t * c.y + 3 * u * t * t * d.y + t * t * t * p.y });
        }
    }
    void shut() { line(first); }
    void part() { lines.push_back({ 1e6f, 0, 0, 0 }); }
    void done() { spans.push_back({ u32(begun), u32(lines.size() - begun) }); }
};
static void decodeFont(const char* s, int font, Outliner& o) {
    auto d1 = [&] { int c = u8(*s++); return c - 35 - (c > '?') - (c > '\\'); };
    auto d2 = [&] { int a = d1(); return a * 90 + d1(); };
    for (int g = 0; g < GLYPHS; ++g) {
        advance_[font * GLYPHS + g] = float(d2()) / 1000;
        o.glyph();
        for (int n = d1(); n > 0; --n) {
            struct P { V2 p; bool on; };
            int count = d2(); vector<P> pts(static_cast<size_t>(count));
            for (P& p : pts) { int x = d2(), y = d2(); p.on = x < 4000; p.p = { float(x % 4000 - 500) / 1000, float(y - 500) / 1000 }; }
            auto mid = [](V2 a, V2 b) { return V2{ (a.x + b.x) / 2, (a.y + b.y) / 2 }; };
            size_t m = pts.size(), st = 0;
            while (st < m && !pts[st].on) ++st;
            V2 start = st < m ? pts[st].p : mid(pts[0].p, pts[m - 1].p);
            if (st == m) st = m - 1;
            o.move(start);
            for (size_t i = 1; i <= m; ++i) {
                const P& p = pts[(st + i) % m];
                if (p.on) { o.line(p.p); continue; }
                const P& q = pts[(st + i + 1) % m];
                if (i == m) { o.quad(p.p, start); break; }
                if (q.on) { o.quad(p.p, q.p); ++i; }
                else o.quad(p.p, mid(p.p, q.p));
            }
            o.shut();
        }
        o.part(); o.done();
    }
}
//  Suits are drawn in a box one unit across, centred on (0.5, 0.35).
static void drawSuits(Outliner& o) {
    const float X = 0.5f, Y = 0.35f;
    auto P = [&](float x, float y) { return V2{ X + x, Y + y }; };
    auto stem = [&](float top) { o.move(P(-.035f, top)); o.cubic(P(-.04f, -.28f), P(-.09f, -.42f), P(-.2f, -.48f)); o.line(P(.2f, -.48f)); o.cubic(P(.09f, -.42f), P(.04f, -.28f), P(.035f, top)); o.shut(); o.part(); };
    auto heart = [&](float f, float y) {
        o.move(P(0, y + f * -.48f));
        o.cubic(P(-.07f, y + f * -.26f), P(-.45f, y + f * -.10f), P(-.45f, y + f * .20f));
        o.cubic(P(-.45f, y + f * .50f), P(-.08f, y + f * .54f), P(0, y + f * .24f));
        o.cubic(P(.08f, y + f * .54f), P(.45f, y + f * .50f), P(.45f, y + f * .20f));
        o.cubic(P(.45f, y + f * -.10f), P(.07f, y + f * -.26f), P(0, y + f * -.48f));
        o.shut(); o.part();
        };
    o.glyph(); heart(-1, .02f); stem(-.1f); o.done();                                   // spades
    o.glyph(); heart(1, 0); o.done();                                                   // hearts
    o.glyph(); o.move(P(0, .5f)); o.quad(P(.15f, .2f), P(.37f, 0)); o.quad(P(.15f, -.2f), P(0, -.5f));   // diamonds
    o.quad(P(-.15f, -.2f), P(-.37f, 0)); o.quad(P(-.15f, .2f), P(0, .5f)); o.shut(); o.part(); o.done();
    o.glyph();                                                                          // clubs
    for (V2 c : { V2{ 0, .24f }, V2{ -.235f, -.10f }, V2{ .235f, -.10f } }) {
        const float r = .225f;
        for (int i = 0; i <= 40; ++i) { float a = float(i) * 6.2831853f / 40; V2 p = P(c.x + r * std::cos(a), c.y + r * std::sin(a)); if (i) o.line(p); else o.move(p); }
        o.shut(); o.part();
    }
    o.move(P(-.09f, .1f)); o.line(P(.09f, .1f)); o.line(P(.12f, -.12f)); o.line(P(-.12f, -.12f)); o.shut(); o.part();
    stem(0); o.done();
}

// ---- cross-stitch charts ----------------------------------------------------
//  r red  k black  g gold  b blue  s skin  n brown  w white  e green  l lips
//  Court cards are the left half and the middle column; the rest is mirrored.
static const char* const COURT[3][17] = {
  { // jack: plumed cap, short hair, round collar
    "......gg..",
    ".....gbg..",
    "....gbrrrr",
    "....rrrrrr",
    "...rrrrrrr",
    "...ggggggg",
    "...nnsssss",
    "...nssksss",
    "...nssssss",
    "...nsssssn",
    "....ssssll",
    ".....sssss",
    ".bbbbkwsss",
    "bbgbbbkwww",
    "bbbbgbbkkk",
    "bgbbbbgbbg",
    "bbbgbbbbbg" },
  { // queen: flower wreath, braids, embroidered blouse
    "......r.g.",
    "....rrgrrr",
    "...rgrrrgr",
    "..erreerre",
    "..eennnnnn",
    "..nnnsssss",
    "..nnssssss",
    "..nnssksss",
    "..nnssssss",
    "..nnnsssll",
    "..nnnnssss",
    "..nnkgggkg",
    ".bnnbkgkgk",
    "brnnbbbbrb",
    "bbnnbrbbbr",
    "rbrrbbrbrb",
    "bbbbrbbrbb" },
  { // king: tall crown, long beard, fur collar
    "...g..g..g",
    "...gg.gggg",
    "...grggrgg",
    "...ggggggg",
    "...kkkkkkk",
    "...nssssss",
    "...nssksss",
    "...nssssss",
    "...nnsnnns",
    "...nnnnnll",
    "...nnnnnnn",
    "...nnnnnnn",
    ".rrkknnnnn",
    "rrgrrknnnn",
    "rrrrgrrknn",
    "rgrrrrrrkn",
    "rrrrgrrgrg" },
};
struct Chart { int x, y, w, h; };
static const int STITCH_W = 160, STITCH_H = 80;
static const Chart CH_JACK{ 0, 0, 19, 17 }, CH_QUEEN{ 20, 0, 19, 17 }, CH_KING{ 40, 0, 19, 17 }, CH_STAR{ 60, 0, 17, 17 },
CH_BACK{ 80, 0, 21, 31 }, CH_BAND{ 0, 40, 34, 25 }, CH_ROW{ 40, 40, 8, 11 }, CH_COL{ 60, 40, 11, 8 },
CH_CORNER{ 80, 40, 11, 11 };

static bool star(int dx, int dy, int h) {                            // the eight-pointed star
    int a = std::max(std::abs(dx), std::abs(dy)), b = std::min(std::abs(dx), std::abs(dy));
    return b >= 1 && a > b && a - b <= h && b <= h;
}
static vector<u8> stitchCharts() {
    vector<u8> t(size_t(STITCH_W * STITCH_H), 0);
    auto put = [&](const Chart& c, int x, int y, int v) { if (x >= 0 && y >= 0 && x < c.w && y < c.h) t[size_t((c.y + y) * STITCH_W + c.x + x)] = u8(v); };
    const string code = ".rkgbsnwel";
    const Chart* court[] = { &CH_JACK, &CH_QUEEN, &CH_KING };
    for (int k = 0; k < 3; ++k) for (int y = 0; y < 17; ++y) for (int x = 0; x < 19; ++x) {
        size_t v = code.find(COURT[k][y][x < 10 ? x : 18 - x]);
        put(*court[k], x, y, v == string::npos ? 0 : int(v));
    }
    for (int y = 0; y < 17; ++y) for (int x = 0; x < 17; ++x) put(CH_STAR, x, y, star(x - 8, y - 8, 4) ? 1 : 0);
    for (int y = 0; y < 11; ++y) for (int x = 0; x < 11; ++x) put(CH_CORNER, x, y, x % 10 == 0 || y % 10 == 0 ? 2 : star(x - 5, y - 5, 2) ? 1 : 0);
    for (int y = 0; y < 31; ++y) for (int x = 0; x < 21; ++x) {       // card back
        int dx = x - 10, dy = y - 15, v = 0, edge = std::min({ x, y, 20 - x, 30 - y });
        if (edge == 0) v = 1;
        else if (edge > 1) {
            if (star(dx, dy, 4)) v = 1;
            else if (std::abs(dx) + std::abs(dy) > 11 || std::abs(dy) > 9) v = (x + y) % 4 == 1 && (x - y + 40) % 4 == 3 ? 2 : (x + y) % 2 ? 0 : 1;
        }
        put(CH_BACK, x, y, v);
    }
    for (int y = 0; y < 25; ++y) for (int x = 0; x < 34; ++x) {       // wide band: stars and diamonds
        int dy = y - 12, dx = x - 8, ex = x - 25, v = 0, ay = std::abs(dy), d = std::abs(ex) + ay;
        if (ay == 12 || ay == 10) v = ay == 12 ? 1 : (x % 2 ? 2 : 0);
        else if (star(dx, dy, 4)) v = 1;
        else if (d == 7 || d == 6) v = 2;
        else if (d == 4 || d == 3) v = 1;
        else if (d <= 1) v = 2;
        else if (std::abs(ex) == 8 && ay >= 6 && ay <= 8) v = (ay == 7) ? 1 : 0;
        put(CH_BAND, x, y, v);
    }
    for (int y = 0; y < 11; ++y) for (int x = 0; x < 8; ++x) {        // narrow border, both ways round
        int dy = y - 5, d = std::abs(x - 4) + std::abs(dy), v = 0;
        if (std::abs(dy) == 5) v = 2;
        else if (d == 3) v = 1;
        else if (d <= 1) v = 1;
        else if (x == 0 && std::abs(dy) <= 1) v = 2;
        put(CH_ROW, x, y, v); put(CH_COL, y, x, v);
    }
    return t;
}

// ---- the list of shapes -----------------------------------------------------
struct Shape { float m[4], pos[2], size[2]; Color c0, c1; float p[4], uv[4]; };
static_assert(sizeof(Shape) == 96, "must match the shader");

static int glyphOf(char ch) {
    u8 c = u8(ch);
    if (c >= 1 && c <= 5) return 94 + c;                             // en dash, apostrophe, dot, minus, times
    if (c == '\'') return 96;
    return c >= 32 && c < 127 ? c - 32 : '?' - 32;
}
static string num(int n) { return n < 0 ? "\004" + std::to_string(-n) : std::to_string(n); }
static string plus(int n) { return n > 0 ? "+" + std::to_string(n) : num(n); }

enum Align { LEFT, CENTRE, RIGHT };
struct Canvas {
    struct T { float a = 1, b = 0, c = 0, d = 1, x = 0, y = 0, alpha = 1; } t;
    vector<T> stack;
    vector<Shape> shapes;

    void push() { stack.push_back(t); }
    void pop() { t = stack.back(); stack.pop_back(); }
    void move(float x, float y) { t.x += t.a * x + t.c * y; t.y += t.b * x + t.d * y; }
    void turn(float r) { float s = std::sin(r), c = std::cos(r); T o = t; t.a = o.a * c + o.c * s; t.b = o.b * c + o.d * s; t.c = o.c * c - o.a * s; t.d = o.d * c - o.b * s; }
    void scale(float x, float y) { t.a *= x; t.b *= x; t.c *= y; t.d *= y; }

    void add(float cx, float cy, float hw, float hh, Color c0, Color c1, float p0, float p1, float p2, float kind, const float uv[4] = nullptr) {
        if (t.alpha <= 0.003f) return;
        Shape s{};
        s.m[0] = t.a; s.m[1] = t.b; s.m[2] = t.c; s.m[3] = t.d;
        s.pos[0] = t.x + t.a * cx + t.c * cy; s.pos[1] = t.y + t.b * cx + t.d * cy;
        s.size[0] = hw; s.size[1] = hh; s.c0 = fade(c0, t.alpha); s.c1 = fade(c1, t.alpha);
        s.p[0] = p0; s.p[1] = p1; s.p[2] = p2; s.p[3] = kind;
        if (uv) std::copy(uv, uv + 4, s.uv);
        shapes.push_back(s);
    }
    void box(float x, float y, float w, float h, float r, Color c) { add(x + w / 2, y + h / 2, w / 2, h / 2, c, c, r, 0, 0, 0); }
    void ring(float x, float y, float w, float h, float r, float th, Color c) { add(x + w / 2, y + h / 2, w / 2, h / 2, c, c, r, th, 0, 0); }
    void shadow(float x, float y, float w, float h, float r, float soft, Color c) { add(x + w / 2, y + h / 2, w / 2, h / 2, c, c, r, 0, soft, 0); }
    void stitch(const Chart& c, float x, float y, float cell, int variant = 0) {
        float uv[4] = { float(c.x), float(c.y), float(c.w), float(c.h) }; Color w{ 1, 1, 1, 1 };
        add(x + float(c.w) * cell / 2, y + float(c.h) * cell / 2, float(c.w) * cell / 2, float(c.h) * cell / 2, w, w, float(variant), 0, 0, 2, uv);
    }
    void glyph(int g, float size, float x, float y, Color c) {       // x, y: pen position on the baseline
        float uv[4] = { float(g % COLS) / COLS, float(g / COLS) / ROWS, 1.f / COLS, 1.f / ROWS }, h = size * CELL_EM / 2;
        add(x - CELL_X * size + h, y - CELL_TOP * size + h, h, h, c, c, 0, 0, 0, 1, uv);
    }
    void suit(int s, float size, float cx, float cy, Color c) { glyph(SUIT_GLYPH + s, size, cx - 0.5f * size, cy + 0.35f * size, c); }
    static float width(Font f, float size, const string& s) { float w = 0; for (char ch : s) w += advance_[f * GLYPHS + glyphOf(ch)]; return w * size; }
    float text(Font f, float size, float x, float y, const string& s, Color c, Align al = LEFT) {
        if (al != LEFT) x -= width(f, size, s) * (al == CENTRE ? 0.5f : 1.f);
        for (char ch : s) { int g = f * GLYPHS + glyphOf(ch); if (ch != ' ') glyph(g, size, x, y, c); x += advance_[g] * size; }
        return x;
    }
    static vector<string> wrap(Font f, float size, float w, const string& s) {
        vector<string> out; string line, word;
        auto flush = [&] {
            if (!line.empty() && width(f, size, line + " " + word) > w) { out.push_back(line); line = word; }
            else line += (line.empty() ? "" : " ") + word;
            word.clear();
            while (width(f, size, line) > w && line.size() > 1) {    // a single word wider than the column
                size_t n = line.size(); while (n > 1 && width(f, size, line.substr(0, n)) > w) --n;
                out.push_back(line.substr(0, n)); line.erase(0, n);
            }
            };
        for (char c : s) if (c == ' ') flush(); else word += c;
        flush(); out.push_back(line);
        return out;
    }
    float para(Font f, float size, float x, float y, float w, const string& s, Color c, float lead = 1.4f) {
        for (auto& l : wrap(f, size, w, s)) { text(f, size, x, y, l, c); y += size * lead; }
        return y;
    }
};

struct Renderer {
    GLuint shapeProg = 0, linenProg = 0, copyProg = 0, vao = 0, ssbo = 0, atlas = 0, stitch = 0, backTex = 0, backFbo = 0;
    int W = 1280, H = 720; float scale = 1, vw = 1280, vh = 720;
    int backScene = -1, backW = 0, backH = 0;

    void init() {
        shapeProg = program({ { GL_VERTEX_SHADER, VERT },{ GL_FRAGMENT_SHADER, FRAG } });
        linenProg = program({ { GL_VERTEX_SHADER, FULL_VERT },{ GL_FRAGMENT_SHADER, LINEN_FRAG } });
        copyProg = program({ { GL_VERTEX_SHADER, FULL_VERT },{ GL_FRAGMENT_SHADER, COPY_FRAG } });
        glGenVertexArrays(1, &vao); glBindVertexArray(vao);
        glGenBuffers(1, &ssbo);
        glGenFramebuffers(1, &backFbo);

        Outliner o; decodeFont(FONT_SLAB, SLAB, o); decodeFont(FONT_SANS, SANS, o); drawSuits(o);
        GLuint comp = program({ { GL_COMPUTE_SHADER, GLYPH_COMP } }), buf[2];
        glGenBuffers(2, buf);
        glBindBufferBase(GL_SHADER_STORAGE_BUFFER, 1, buf[0]);
        glBufferData(GL_SHADER_STORAGE_BUFFER, GLsizeiptr(o.lines.size() * 16), o.lines.data(), GL_STATIC_DRAW);
        glBindBufferBase(GL_SHADER_STORAGE_BUFFER, 2, buf[1]);
        glBufferData(GL_SHADER_STORAGE_BUFFER, GLsizeiptr(o.spans.size() * 8), o.spans.data(), GL_STATIC_DRAW);
        int levels = 5;
        glGenTextures(1, &atlas); glActiveTexture(GL_TEXTURE0); glBindTexture(GL_TEXTURE_2D, atlas);
        glTexStorage2D(GL_TEXTURE_2D, levels, GL_R16F, COLS * CELL, ROWS * CELL);
        glBindImageTexture(0, atlas, 0, GL_FALSE, 0, GL_WRITE_ONLY, GL_R16F);
        glUseProgram(comp);
        glUniform1i(glGetUniformLocation(comp, "uCell"), CELL); glUniform1i(glGetUniformLocation(comp, "uCols"), COLS);
        glUniform3f(glGetUniformLocation(comp, "uBox"), CELL_EM, CELL_X, CELL_TOP);
        glDispatchCompute(COLS * CELL / 8, ROWS * CELL / 8, 1);
        glMemoryBarrier(GL_TEXTURE_FETCH_BARRIER_BIT | GL_TEXTURE_UPDATE_BARRIER_BIT);
        glGenerateMipmap(GL_TEXTURE_2D);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR_MIPMAP_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
        glDeleteProgram(comp); glDeleteBuffers(2, buf);

        vector<u8> t = stitchCharts();
        glGenTextures(1, &stitch); glActiveTexture(GL_TEXTURE1); glBindTexture(GL_TEXTURE_2D, stitch);
        glPixelStorei(GL_UNPACK_ALIGNMENT, 1);
        glTexStorage2D(GL_TEXTURE_2D, 1, GL_R8UI, STITCH_W, STITCH_H);
        glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, STITCH_W, STITCH_H, GL_RED_INTEGER, GL_UNSIGNED_BYTE, t.data());
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_NEAREST);

        glDisable(GL_DEPTH_TEST);
        glBlendFuncSeparate(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA, GL_ONE, GL_ONE_MINUS_SRC_ALPHA);
        if (GLenum e = glGetError()) fail("OpenGL error " + std::to_string(e) + " while starting");
    }
    void resize(int w, int h) {
        W = std::max(w, 1); H = std::max(h, 1);
        scale = std::min(float(W) / 1280, float(H) / 720);
        vw = float(W) / scale; vh = float(H) / scale;
    }
    void shapes(const Canvas& c) {
        if (c.shapes.empty()) return;
        glUseProgram(shapeProg);
        glUniform2f(glGetUniformLocation(shapeProg, "uView"), vw, vh);
        glUniform1f(glGetUniformLocation(shapeProg, "uScale"), scale);
        glBindBufferBase(GL_SHADER_STORAGE_BUFFER, 0, ssbo);
        glBufferData(GL_SHADER_STORAGE_BUFFER, GLsizeiptr(c.shapes.size() * sizeof(Shape)), c.shapes.data(), GL_STREAM_DRAW);
        glEnable(GL_BLEND);
        glDrawArraysInstanced(GL_TRIANGLE_STRIP, 0, 4, GLsizei(c.shapes.size()));
        glDisable(GL_BLEND);
    }
    //  The cloth never moves, so it is drawn once per scene and size, then copied.
    template <class F> void backdrop(int scene, F embroider) {
        glViewport(0, 0, W, H);
        if (scene != backScene || W != backW || H != backH) {
            backScene = scene; backW = W; backH = H;
            if (backTex) glDeleteTextures(1, &backTex);
            glGenTextures(1, &backTex); glActiveTexture(GL_TEXTURE2); glBindTexture(GL_TEXTURE_2D, backTex);
            glTexStorage2D(GL_TEXTURE_2D, 1, GL_RGBA8, W, H);
            glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_NEAREST);
            glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_NEAREST);
            glBindFramebuffer(GL_FRAMEBUFFER, backFbo);
            glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, backTex, 0);
            glUseProgram(linenProg);
            glUniform2f(glGetUniformLocation(linenProg, "uPixels"), float(W), float(H));
            glUniform1f(glGetUniformLocation(linenProg, "uScale"), scale);
            glDrawArrays(GL_TRIANGLES, 0, 3);
            Canvas c; embroider(c); shapes(c);
            glBindFramebuffer(GL_FRAMEBUFFER, 0);
        }
        glUseProgram(copyProg);
        glDrawArrays(GL_TRIANGLES, 0, 3);
    }
};

// ============================================================================
//  5. THE TABLE, MENUS AND MAIN LOOP
// ============================================================================

static const float CW = 112, CH = 157;                               // card size at full scale
static const float PI = 3.14159265f;
static Color suitColor(int s) { return s == HEARTS || s == DIAMONDS ? PIP_RED : PIP_BLACK; }

//  Centred on the current origin.
static void drawCardFace(Canvas& c, int card) {
    int s = suitOf(card), r = rankOf(card);
    Color col = suitColor(s);
    c.box(-CW / 2, -CH / 2, CW, CH, 9, CARD);
    c.ring(-CW / 2, -CH / 2, CW, CH, 9, 1, fade(INK, 0.28f));
    bool court = r >= 4 && r <= 6;
    if (court) {
        const Chart& ch = r == 4 ? CH_JACK : r == 5 ? CH_QUEEN : CH_KING;
        float cell = 3.35f, w = 19 * cell, h = 17 * cell;
        int blue = s == SPADES || s == CLUBS;
        for (int k = 0; k < 2; ++k) { c.push(); c.turn(k ? PI : 0); c.stitch(ch, -w / 2, -h, cell, blue); c.pop(); }
        c.box(-w / 2, -0.6f, w, 1.2f, 0, fade(col, 0.6f));
    }
    for (int k = 0; k < 2; ++k) {
        c.push(); c.turn(k ? PI : 0);
        string n = rankName(card);
        float x = -CW / 2 + 14.5f;
        if (n == "10") { c.text(SLAB, 23, x - 11, -CH / 2 + 26, "1", col); c.text(SLAB, 23, x - 2, -CH / 2 + 26, "0", col); }
        else c.text(SLAB, n == "Q" ? 23.f : 26.f, x, -CH / 2 + 27, n, col, CENTRE);
        c.suit(s, 16, x, -CH / 2 + 41, col);
        c.pop();
    }
    if (court) return;
    if (r == 7) { c.suit(s, s == SPADES ? 64.f : 50.f, 0, 0, col); return; }
    static const vector<std::pair<float, float>> PIPS[] = {
        { { -1, -1 },{ 1, -1 },{ 0, -.5f },{ -1, 0 },{ 1, 0 },{ -1, 1 },{ 1, 1 } },
        { { -1, -1 },{ 1, -1 },{ 0, -.5f },{ -1, 0 },{ 1, 0 },{ 0, .5f },{ -1, 1 },{ 1, 1 } },
        { { -1, -1 },{ 1, -1 },{ -1, -.333f },{ 1, -.333f },{ 0, 0 },{ -1, .333f },{ 1, .333f },{ -1, 1 },{ 1, 1 } },
        { { -1, -1 },{ 1, -1 },{ 0, -.667f },{ -1, -.333f },{ 1, -.333f },{ -1, .333f },{ 1, .333f },{ 0, .667f },{ -1, 1 },{ 1, 1 } },
        { { -1, -1 },{ 1, -1 },{ 0, 0 },{ -1, 1 },{ 1, 1 } },
        { { 0, -1 },{ 0, 0 },{ 0, 1 } } };
    const auto& pips = card == FIVE_HEARTS ? PIPS[4] : card == THREE_SPADES ? PIPS[5] : PIPS[r];
    for (auto [x, y] : pips) { c.push(); c.move(x * 20, y * 49); if (y > 0.01f) c.turn(PI); c.suit(s, 23, 0, 0, col); c.pop(); }
    if (cardPoints(card)) {                                          // the two cards that matter say so
        c.ring(-CW / 2 + 4, -CH / 2 + 4, CW - 8, CH - 8, 6, 2, card == FIVE_HEARTS ? GOLD : INK);
        string p = plus(cardPoints(card));
        for (int k = 0; k < 2; ++k) { c.push(); c.turn(k ? PI : 0); c.text(SANS, 16, CW / 2 - 11, -CH / 2 + 24, p, card == FIVE_HEARTS ? rgb(0x8A5D00) : INK, RIGHT); c.pop(); }
    }
}
static void drawCardBack(Canvas& c) {
    c.box(-CW / 2, -CH / 2, CW, CH, 9, CARD);
    c.ring(-CW / 2, -CH / 2, CW, CH, 9, 1, fade(INK, 0.28f));
    c.stitch(CH_BACK, -21 * 4.65f / 2, -31 * 4.65f / 2, 4.65f);
}

struct Sprite {
    enum Zone { NONE, HAND, TRICK, GONE } zone = NONE;
    float x = 0, y = 0, rot = 0, size = 1, face = 0, alpha = 1;      // face: 0 back, 1 front
    float tx = 0, ty = 0, trot = 0, tsize = 1, tface = 1, talpha = 1;
    double wait = 0; int order = 0;
    void aim(float ax, float ay, float ar, float as) { tx = ax; ty = ay; trot = ar; tsize = as; }
    void step(float dt, double t) {
        if (t < wait) return;
        float k = 1 - std::exp(-dt * 11), f = 1 - std::exp(-dt * 9);
        x += (tx - x) * k; y += (ty - y) * k; rot += (trot - rot) * k; size += (tsize - size) * k; face += (tface - face) * f;
        alpha += (talpha - alpha) * (1 - std::exp(-dt * 7));
    }
    void draw(Canvas& c, int card, float dim, float lift, bool mark = false, bool fresh = false) const {
        if (zone == NONE || alpha < 0.02f) return;
        c.push(); c.move(x, y); c.turn(rot); c.scale(size, size); c.t.alpha *= alpha;
        c.shadow(-CW / 2 + 2, -CH / 2 + 4 + lift * 4, CW - 4, CH - 4, 9, 7 + lift * 7, rgb(0x1A1408, 0.38f));
        if (mark) c.shadow(-CW / 2 - 5, -CH / 2 - 5, CW + 10, CH + 10, 13, 9, fade(GOLD, 0.95f));
        float turn = std::cos((1 - face) * PI);
        c.scale(std::max(0.02f, std::fabs(turn)), 1);
        if (turn > 0) drawCardFace(c, card); else drawCardBack(c);
        if (dim > 0) c.box(-CW / 2, -CH / 2, CW, CH, 9, fade(rgb(0x8E8672), dim));
        if (fresh) c.ring(-CW / 2, -CH / 2, CW, CH, 9, 4, BLUE);     // picked to pass, or just passed to me
        if (mark) c.ring(-CW / 2 - 3, -CH / 2 - 3, CW + 6, CH + 6, 11, 4, GOLD);
        c.pop();
    }
};

enum Screen { SC_MENU, SC_SOLO, SC_HOST, SC_JOIN, SC_RULES, SC_TABLE };
enum Focus { F_NONE, F_NAME, F_ADDRESS, F_CHAT };
enum { KEY_LEFT = 1001, KEY_RIGHT };

struct App {
    Renderer gl; Canvas c;
    Screen screen = SC_MENU, back = SC_MENU;
    Focus focus = F_NONE;
    string name = "You", address, typed, notice;
    Rules rules; int level = 1; int port = DEFAULT_PORT;
    std::unique_ptr<Host> host; Client client; Dialer dialer; Finder finder;
    string joined;                                                   // address of the table we are at, if remote
    bool menuOpen = false, lastOpen = false, full = false, quitting = false;

    float mx = -1, my = -1, px = -1, py = -1; bool down = false, pressed = false, released = false;
    vector<int> keys;
    bool live = true;                                                // false while something covers the controls
    double last = now(), busyUntil = 0;

    View shown; bool haveShown = false;                              // what the sprites currently represent
    Sprite card[32]; double dealt = 0; int picked = -1; string caption;
    vector<int> chosen; double giftUntil = 0;                        // cards picked to pass; how long to say what I was given
    int sentBidSeq = -1;
    Coach coach; bool coachOn = false; int lesson = -1;              // lesson: page of the introduction, -1 when done

    // ---- small widgets ------------------------------------------------------
    bool over(float x, float y, float w, float h) const { return live && mx >= x && mx < x + w && my >= y && my < y + h; }
    bool clicked(float x, float y, float w, float h) const { return over(x, y, w, h) && released && px >= x && px < x + w && py >= y && py < y + h; }
    enum Look { PLAIN, STRONG, QUIET };
    bool button(float x, float y, float w, float h, const string& label, Look look = PLAIN, bool on = true, float size = 19) {
        bool hov = on && over(x, y, w, h), held = hov && down;
        Color fill = look == STRONG ? RED : PAPER, txt = look == STRONG ? PAPER : INK;
        if (hov) fill = look == STRONG ? rgb(0x8C1522) : rgb(0xFFFFFF);
        if (!on) { fill = fade(PAPER, 0.35f); txt = fade(INK, 0.42f); }
        if (look == QUIET) { if (hov) c.box(x, y, w, h, 6, fade(INK, 0.12f)); }
        else {
            if (on && !held) c.shadow(x, y + 2, w, h, 6, 4, fade(INK, 0.30f));
            c.box(x, y, w, h, 6, fill);
            if (look == PLAIN) c.ring(x, y, w, h, 6, 1.2f, fade(INK, on ? 0.55f : 0.2f));
        }
        c.text(SANS, size, x + w / 2, y + h / 2 + size * 0.35f, label, txt, CENTRE);
        return on && clicked(x, y, w, h);
    }
    bool link(float x, float y, const string& label) {               // x is where the word starts
        return button(x - 12, y, Canvas::width(SANS, 18, label) + 24, 34, label, QUIET, true, 18);
    }
    void paper(float x, float y, float w, float h) {
        c.shadow(x, y + 5, w, h, 8, 16, rgb(0x1A1408, 0.45f));
        c.box(x, y, w, h, 8, PAPER);
    }
    void field(Focus f, float x, float y, float w, const string& value, const string& hint) {
        bool on = focus == f;
        if (clicked(x, y, w, 40)) { focus = f; typed = value; }
        c.box(x, y, w, 40, 6, rgb(0xFFFFFF));
        c.ring(x, y, w, 40, 6, on ? 2.2f : 1.2f, on ? RED : fade(INK, 0.55f));
        string s = on ? typed : value;
        if (s.empty() && !on) { c.text(SANS, 18, x + 12, y + 26, hint, GREY); return; }
        while (Canvas::width(SANS, 18, s) > w - 28) s.erase(0, 1);
        float e = c.text(SANS, 18, x + 12, y + 26, s, INK);
        if (on && std::fmod(now(), 1.0) < 0.55) c.box(e + 1.5f, y + 10, 1.6f, 20, 0, INK);
    }
    void choice(float x, float y, float w, const string& label, const string& note, const vector<string>& opts, int& value) {
        c.text(SANS, 19, x, y + 20, label, INK);
        if (!note.empty()) c.para(SANS, 15, x, y + 41, w - 300, note, GREY, 1.3f);
        float bw = 84, bx = x + w - bw * float(opts.size());
        c.box(bx, y, bw * float(opts.size()), 36, 6, fade(INK, 0.12f));
        for (size_t i = 0; i < opts.size(); ++i) {
            float ox = bx + bw * float(i); bool sel = int(i) == value;
            if (sel) c.box(ox + 2, y + 2, bw - 4, 32, 5, INK);
            else if (over(ox, y, bw, 36)) c.box(ox + 2, y + 2, bw - 4, 32, 5, fade(INK, 0.14f));
            c.text(SANS, 17, ox + bw / 2, y + 24, opts[i], sel ? PAPER : INK, CENTRE);
            if (clicked(ox, y, bw, 36)) value = int(i);
        }
    }
    bool houseRules(float x, float y, float w) {
        Rules r0 = rules; int l0 = level;
        choice(x, y, w, "Computer players", "", { "Easy", "Medium", "Hard" }, level);
        int mb = rules.minBid - 5, st = rules.sixtyTwo ? 0 : 1, go = rules.bidToGoOut ? 0 : 1, ps = rules.pass;
        choice(x, y + 56, w, "Lowest bid", "", { "5", "6", "7" }, mb);
        choice(x, y + 112, w, "Cards to pass", "Face down, to your partner, before the bidding.", { "0", "1", "2" }, ps);
        choice(x, y + 184, w, "Play to 62 after a no trump is made", "Otherwise the game always ends at 52.", { "Yes", "No" }, st);
        choice(x, y + 256, w, "Bid to go out", "Within 7 of the target, you only add points on your own bid.", { "Yes", "No" }, go);
        rules.minBid = u8(mb + 5); rules.pass = u8(ps); rules.sixtyTwo = st == 0; rules.bidToGoOut = go == 0;
        return rules.minBid != r0.minBid || rules.pass != r0.pass || rules.sixtyTwo != r0.sixtyTwo || rules.bidToGoOut != r0.bidToGoOut || level != l0;
    }

    // ---- moving between screens ---------------------------------------------
    void commitField() {
        if (focus == F_NAME) { string n = cleanText(typed, NAME_MAX_LEN); if (!n.empty()) name = n; }
        if (focus == F_ADDRESS) address = cleanText(typed, 80);
        focus = F_NONE;
    }
    void go(Screen s) { commitField(); if (screen == SC_JOIN && s != SC_JOIN) { finder.stop(); dialer.cancel(); } screen = s; notice.clear(); if (s == SC_JOIN) finder.start(); }
    void leave() {
        client.close(); host.reset(); client.token = 0; client.lost.clear(); joined.clear();
        coach.forget(); coachOn = false; lesson = -1;
        menuOpen = lastOpen = false; haveShown = false; go(SC_MENU);
    }
    void openTable(bool network, bool tutorial = false) {
        commitField();
        coach.forget(); coachOn = tutorial; lesson = tutorial ? 0 : -1;
        host = std::make_unique<Host>();
        if (tutorial) host->configure(Rules(), 0); else host->configure(rules, level);
        if (network && !host->open(port)) { host.reset(); notice = "Couldn't open port " + std::to_string(port) + ". Is another table already running here?"; return; }
        client.close(); client.token = 0; client.attach(host->attachLocal(name)); joined.clear();
        if (!network) host->begin();
        haveShown = false; menuOpen = false; screen = SC_TABLE;
    }
    void dial(const string& to) { commitField(); if (to.empty()) { notice = "Type an address first."; return; } joined = to; notice = "Connecting to " + to + "..."; dialer.start(to); }

    // ---- following the game -------------------------------------------------
    int  rel(int seat) const { return (seat - shown.me + 4) & 3; }   // 0 me, 1 left, 2 across, 3 right
    V2   seatSpot(int r) const { float w = gl.vw, h = gl.vh; return r == 0 ? V2{ w / 2, h - 92 } : r == 1 ? V2{ 30, h * 0.53f } : r == 2 ? V2{ w / 2, 22 } : V2{ w - 30, h * 0.53f }; }
    V2   middle() const { return { gl.vw / 2, gl.vh * 0.415f }; }
    string who(int seat) const { return seat == shown.me ? "You" : shown.name[seat]; }
    string verb(int seat, const string& you, const string& they) const { return seat == shown.me ? "You " + you : shown.name[seat] + " " + they; }

    void follow(const View& n) {
        double t = now();
        if (!haveShown) sentBidSeq = -1;                             // a new table counts from zero again
        bool newHand = !haveShown || n.handNo != shown.handNo || (shown.phase == PH_LOBBY && n.phase != PH_LOBBY) || n.me != shown.me;
        bool joinedLate = newHand && n.nPlayed > 0;
        const u32 had = newHand ? n.hand : shown.hand;
        shown = n; haveShown = true;
        if (n.phase == PH_LOBBY) return;
        if (newHand) {
            caption.clear(); picked = -1; lastOpen = false; giftUntil = 0;
            dealt = joinedLate ? t - 9 : t;
            V2 from = seatSpot(rel(n.dealer));
            int k = 0;
            for (int i = 0; i < 32; ++i) {
                card[i] = Sprite();
                if (!(n.hand & bit(i))) continue;
                Sprite& s = card[i];
                s.zone = Sprite::HAND; s.x = from.x; s.y = from.y; s.size = 0.55f; s.wait = dealt + 0.07 * k++;
            }
        }
        if (newHand || n.phase != PH_PASS) chosen.clear();
        if (const u32 in = n.hand & ~had) {                          // everyone has passed: cards change hands
            V2 p = seatSpot(2);
            for (int i = 0; i < 32; ++i) {
                Sprite& s = card[i];
                if (in & bit(i)) { s = Sprite(); s.zone = Sprite::HAND; s.x = p.x; s.y = p.y; s.size = 0.55f; }
                else if (n.gave & had & bit(i)) { s.zone = Sprite::GONE; s.aim(p.x, p.y, 0, 0.55f); s.tface = 0; s.talpha = 0; }
            }
            giftUntil = t + 5; wake(5.5);
        }
        auto tr = tricksOf(n);
        bool showLast = n.phase == PH_PLAY || n.phase == PH_TRICK;
        for (size_t i = 0; i < tr.size(); ++i) {
            bool current = showLast && i + 1 == tr.size() && (tr[i].n < 4 || n.phase == PH_TRICK);
            for (int k = 0; k < tr[i].n; ++k) {
                int id = tr[i].card[k], seat = (tr[i].leader + k) & 3; Sprite& s = card[id];
                if (current) {
                    if (s.zone == Sprite::NONE || s.zone == Sprite::GONE) { V2 p = seatSpot(rel(seat)); s = Sprite(); s.x = p.x; s.y = p.y; s.size = 0.55f; s.rot = rel(seat) == 1 ? PI / 2 : rel(seat) == 3 ? -PI / 2 : 0; }
                    s.zone = Sprite::TRICK; s.order = int(i) * 4 + k; s.wait = 0; s.tface = 1;
                }
                else if (s.zone != Sprite::GONE) {
                    if (s.zone == Sprite::NONE) s.alpha = 0;
                    s.zone = Sprite::GONE; s.talpha = 0; V2 p = seatSpot(rel(tr[i].winner)); s.aim(p.x, p.y, 0, 0.4f);
                }
            }
        }
        if (n.phase == PH_TRICK) {
            const TrickInfo& k = tr.back(); caption = verb(k.winner, "take the trick", "takes the trick");
            bool five = false, three = false;
            for (int x : k.card) { five |= x == FIVE_HEARTS; three |= x == THREE_SPADES; }
            if (five && three) caption = verb(k.winner, "take the 5 and the 3", "takes the 5 and the 3") + ": +3 points";
            else if (five)  caption = verb(k.winner, "take the 5 of hearts", "takes the 5 of hearts") + ": +6 points";
            else if (three) caption = verb(k.winner, "take the 3 of spades", "takes the 3 of spades") + ": \0042 points";
        }
        else caption.clear();
        if (!(picked >= 0 && (n.hand & bit(picked)))) picked = -1;
    }

    // ---- menu screens -------------------------------------------------------
    void drawMenu() {
        float w = gl.vw, x = w / 2 - 520;
        c.text(SLAB, 132, x - 6, 172, "Three-Spot", INK);
        c.text(SANS, 20, x, 214, "Four players, 32 cards, and one five of hearts.", INK);
        c.text(SANS, 16, x, 262, "Your name", INK);
        field(F_NAME, x, 272, 300, name, "Your name");
        if (button(x, 336, 300, 50, "Play the computer", STRONG)) go(SC_SOLO);
        if (button(x, 398, 145, 46, "Tutorial")) { openTable(false, true); return; }
        if (button(x + 155, 398, 145, 46, "How to play")) { commitField(); back = SC_MENU; screen = SC_RULES; }
        if (button(x, 456, 145, 46, "Host a table")) go(SC_HOST);
        if (button(x + 155, 456, 145, 46, "Join a table")) go(SC_JOIN);
        if (link(x, 520, "Quit")) quitting = true;
        static const int SHOW[] = { 8 * CLUBS + 4, 8 * DIAMONDS + 6, THREE_SPADES, 8 * SPADES + 5, FIVE_HEARTS };
        for (int i = 0; i < 5; ++i) {
            float a = (float(i) - 2) * 0.17f;
            Sprite s; s.zone = Sprite::HAND; s.face = 1; s.size = 1.55f; s.rot = a;
            s.x = w / 2 + 260 + std::sin(a) * 560; s.y = 880 - std::cos(a) * 560;
            s.draw(c, SHOW[i], 0, 0.6f);
        }
    }
    void title(const string& s, float x) { if (link(x, 40, "Back")) go(SC_MENU); c.text(SLAB, 50, x, 124, s, INK); }

    void drawSetup(bool network) {
        float x = gl.vw / 2 - 380;
        title(network ? "Host a table" : "Play the computer", x);
        paper(x, 152, 760, network ? 412 : 392);
        houseRules(x + 32, 182, 696);
        if (network) c.text(SANS, 16, x + 32, 538, "Other people join from this network, or over the internet through port " + std::to_string(port) + ".", GREY);
        if (button(x + 560, network ? 584.f : 566.f, 200, 52, network ? "Open the table" : "Deal", STRONG) || enterPressed()) openTable(network);
        if (!notice.empty()) c.text(SANS, 18, x, 616, notice, RED);
    }
    void drawJoin() {
        float x = gl.vw / 2 - 380;
        title("Join a table", x);
        paper(x, 152, 760, 400);
        c.text(SANS, 19, x + 32, 194, "On this network", INK);
        float y = 210;
        if (finder.tables.empty()) c.text(SANS, 17, x + 32, 236, "Looking for tables...", GREY);
        string pick;
        for (size_t i = 0; i < finder.tables.size() && i < 4; ++i, y += 48) {
            auto& t = finder.tables[i];
            c.text(SANS, 19, x + 32, y + 26, t.host + "'s table", INK);
            c.text(SANS, 16, x + 250, y + 26, (t.playing ? "playing, " : "waiting, ") + std::to_string(t.open) + (t.open == 1 ? " seat open" : " seats open"), GREY);
            if (button(x + 608, y, 120, 38, "Join", PLAIN, t.open > 0 && !dialer.job)) pick = t.address;
        }
        c.box(x + 32, 420, 696, 1, 0, fade(INK, 0.2f));
        c.text(SANS, 19, x + 32, 454, "By address", INK);
        field(F_ADDRESS, x + 32, 470, 560, address, "192.168.1.20 or a name, with :port if it isn't 5253");
        if (button(x + 608, 470, 120, 40, "Join", STRONG, !dialer.job) || (enterPressed() && !dialer.job)) { commitField(); pick = address.empty() ? " " : address; }
        if (pick == " ") notice = "Type an address first."; else if (!pick.empty()) dial(pick);
        if (!notice.empty()) c.text(SANS, 18, x, 584, notice, dialer.job ? INK : RED);
        sock_t s; string err;
        if (dialer.poll(s, err)) {
            if (s == NO_SOCK) notice = err;
            else { client.attachSocket(s, name); haveShown = false; menuOpen = false; finder.stop(); notice.clear(); screen = SC_TABLE; }
        }
    }
    void drawRules() {
        float x = gl.vw / 2 - 480;
        link(x, 24, "Back");                                         // a click anywhere goes back; see below
        c.text(SLAB, 42, x, 96, "How to play", INK);
        paper(x, 114, 960, 574);
        struct P { const char* head; string body; };
        const Rules& r = screen == SC_RULES && back == SC_TABLE ? shown.rules : rules;
        const P left[] = {
            { "The deck", "Eights to aces in every suit, the 7 of clubs and the 7 of diamonds, plus the 5 of hearts and the 3 of spades. Everyone gets eight cards. You and the person across from you are partners." },
            { "The points", "Each trick is worth 1 point. Whoever takes the 5 of hearts gets 5 more, and whoever takes the 3 of spades loses 3. That makes 10 points in every hand." },
            { "Passing", r.pass ? "Before the bidding, everyone passes " + count(r.pass, "card") + " face down to their partner." : string("You can also set the game so partners pass each other 1 or 2 cards before the bidding.") },
            { "Bidding", "Starting left of the dealer, everyone gets one turn to bid or pass. You're bidding how many points your side will take, from " + std::to_string(r.minBid) + " to 12. A bid of 7 no means 7 with no trump, and it beats a plain 7. The dealer goes last and can take the bid for the same amount. If everyone else passes, the dealer has to bid." } };
        const P right[] = {
            { "The play", "The highest bidder names trump, unless the bid was no trump, and leads the first card. Follow suit if you can. If you can't, play anything. The highest trump takes the trick, or the highest card of the suit led. The winner leads next." },
            { "Keeping score", "Make your bid and you score everything you took. Miss it and you lose what you bid. No trump counts double both ways. The other side scores what they took." },
            { "Winning", string("First to 52 wins") + (r.sixtyTwo ? ", or 62 once anyone has made a no trump bid." : ".") + (r.bidToGoOut ? " Within 7 of the target, you only add points on hands where your side won the bid." : "") + " If both sides get there on the same hand, the bidders win." },
            { "Keys", "Left and right pick a card, Enter plays it. T to talk, L for the last trick, C for the coach when you play the computer, F for full screen, Esc for the menu." } };
        float y = 156; for (auto& p : left) { c.text(SLAB, 23, x + 36, y, p.head, RED); y = c.para(SANS, 17, x + 36, y + 27, 424, p.body, INK, 1.42f) + 22; }
        y = 156;       for (auto& p : right) { c.text(SLAB, 23, x + 500, y, p.head, RED); y = c.para(SANS, 17, x + 500, y + 27, 424, p.body, INK, 1.42f) + 18; }
        if (released) screen = back;
    }

    void drawLobby() {
        const View& v = client.v; float x = gl.vw / 2 - 480;
        bool mine = v.me == v.hostSeat;
        c.text(SLAB, 46, x, 76, mine ? "Your table" : v.name[v.hostSeat] + "'s table", INK);
        static const string addr = myAddress();
        if (mine) c.text(SANS, 18, x, 108, "Others can join at " + addr + (v.port != DEFAULT_PORT ? ":" + std::to_string(v.port) : "") + ". Empty seats are played by the computer.", INK);
        else c.text(SANS, 18, x, 108, "Waiting for " + v.name[v.hostSeat] + " to deal. Pick a seat across from the partner you want.", INK);
        float cx = x + 228, cy = 350;
        c.shadow(cx - 70, cy - 70, 140, 140, 10, 12, rgb(0x1A1408, 0.35f));
        c.box(cx - 70, cy - 70, 140, 140, 10, rgb(0x5E4630));
        c.stitch(CH_STAR, cx - 42.5f, cy - 42.5f, 5);
        static const V2 AT[] = { { 0, 118 },{ -155, 0 },{ 0, -118 },{ 155, 0 } };
        for (int s = 0; s < 4; ++s) {
            int r = (s - v.me + 4) & 3; float sx = cx + AT[r].x - 71, sy = cy + AT[r].y - 30;
            bool ai = v.kind[s] == SEAT_AI;
            if (ai) {
                if (button(sx, sy, 142, 60, "", PLAIN)) client.sit(s);
                c.text(SANS, 18, sx + 71, sy + 26, "Computer", INK, CENTRE); c.text(SANS, 15, sx + 71, sy + 47, "Sit here", RED, CENTRE);
            }
            else {
                c.shadow(sx, sy + 2, 142, 60, 6, 4, fade(INK, 0.3f)); c.box(sx, sy, 142, 60, 6, s == v.me ? INK : rgb(0x1F4668));
                c.text(SANS, 19, sx + 71, sy + 27, v.name[s], PAPER, CENTRE);
                c.text(SANS, 15, sx + 71, sy + 47, s == v.me ? "you" : r == 2 ? "your partner" : "other side", fade(PAPER, 0.85f), CENTRE);
            }
        }
        float rx = x + 490;
        paper(rx, 138, 470, 424);
        if (mine) {
            Rules keep = v.rules; rules = keep; level = v.level;
            lobbyRules(rx + 26, 158, 418);
        }
        else {
            static const char* const LV[] = { "Easy", "Medium", "Hard" };
            c.text(SLAB, 24, rx + 26, 182, "House rules", INK);
            const std::pair<string, string> rows[] = { { "Computer players", LV[v.level] },{ "Lowest bid", std::to_string(v.rules.minBid) },{ "Cards to pass", std::to_string(v.rules.pass) },
                { "62 after a no trump is made", v.rules.sixtyTwo ? "Yes" : "No" },{ "Bid to go out", v.rules.bidToGoOut ? "Yes" : "No" } };
            float y = 222; for (auto& [a, b] : rows) { c.text(SANS, 18, rx + 26, y, a, INK); c.text(SANS, 18, rx + 444, y, b, INK, RIGHT); y += 34; }
        }
        drawChat(rx + 26, 400, 418, 148, 5, true);
        if (mine && button(rx + 270, 580, 200, 52, "Deal", STRONG)) client.start();
        if (button(x, 586, 150, 42, mine ? "Close table" : "Leave", PLAIN)) leave();
    }
    void lobbyRules(float x, float y, float w) {
        int mb = rules.minBid - 5, st = rules.sixtyTwo ? 0 : 1, gq = rules.bidToGoOut ? 0 : 1, lv = level, ps = rules.pass, a = mb, b = st, d = gq, e = lv, f = ps;
        choice(x, y, w, "Computers", "", { "Easy", "Medium", "Hard" }, lv);
        choice(x, y + 46, w, "Lowest bid", "", { "5", "6", "7" }, mb);
        choice(x, y + 92, w, "Cards to pass", "", { "0", "1", "2" }, ps);
        choice(x, y + 138, w, "62 after a no trump", "", { "Yes", "No" }, st);
        choice(x, y + 184, w, "Bid to go out", "", { "Yes", "No" }, gq);
        if (mb != a || st != b || gq != d || lv != e || ps != f) { rules.minBid = u8(mb + 5); rules.pass = u8(ps); rules.sixtyTwo = st == 0; rules.bidToGoOut = gq == 0; level = lv; client.config(rules, level); }
    }
    void drawChat(float x, float y, float w, float h, size_t maxLines, bool always) {
        double t = now();
        struct L { string s; Color col; float a; };
        vector<L> out;
        for (auto& l : client.chat) {
            float a = always || focus == F_CHAT ? 1.f : float(std::clamp(14.0 - (t - l.at), 0.0, 1.0));
            if (a <= 0) continue;
            bool first = true;
            for (auto& s : Canvas::wrap(SANS, 16, w, l.who + ": " + l.text)) { out.push_back({ s, first ? INK : INK, a }); first = false; }
        }
        size_t from = out.size() > maxLines ? out.size() - maxLines : 0;
        float by = y + h - 40, ly = by - 12 - float(out.size() - from - 1) * 21;
        if (!always && out.size() > from) c.box(x - 8, ly - 19, w + 16, float(out.size() - from) * 21 + 8, 6, fade(PAPER, 0.88f * out.back().a));
        for (size_t i = from; i < out.size(); ++i, ly += 21) c.text(SANS, 16, x, ly, out[i].s, fade(out[i].col, out[i].a));
        if (always || focus == F_CHAT) field(F_CHAT, x, by, w, "", "Say something");
        else if (button(x, by, 74, 36, "Talk", PLAIN, true, 17)) { focus = F_CHAT; typed.clear(); }
    }

    // ---- the game itself ----------------------------------------------------
    bool enterPressed() { for (int& k : keys) if (k == 13 && live && focus == F_NONE) { k = 0; return true; } return false; }
    bool keyPressed(int a) { for (int& k : keys) if (live && focus == F_NONE && (k == a || (k < 128 && k >= 'a' && k <= 'z' && k - 32 == a))) { k = 0; return true; } return false; }

    vector<int> sortedHand(u32 h) const {
        vector<int> o;
        for (int s : { SPADES, HEARTS, CLUBS, DIAMONDS }) for (int r = 7; r >= 0; --r) if (h & bit(s * 8 + r)) o.push_back(s * 8 + r);
        return o;
    }
    void plate(int seat) {
        int r = rel(seat); const View& v = shown;
        bool turn = v.phase == PH_PASS ? !v.passed[seat] : v.turn == seat && (v.phase == PH_BID || v.phase == PH_TRUMP || v.phase == PH_PLAY);
        string n = v.name[seat];
        string sub = r == 2 ? "partner" : "";
        if (v.kind[seat] == SEAT_AWAY) sub = "away";
        string d = seat == v.dealer ? "dealer" : "";
        if (!d.empty()) sub = sub.empty() ? d : sub + ", " + d;
        float w = Canvas::width(SANS, 18, n) + 26 + (sub.empty() ? 0 : Canvas::width(SANS, 15, sub) + 9), h = 32;
        V2 p = seatSpot(r); float x, y;
        if (r == 2) { x = p.x - w / 2; y = 82; }
        else if (r == 1) { x = 20; y = p.y + 124; }
        else { x = gl.vw - 20 - w; y = p.y + 124; }
        c.shadow(x, y + 2, w, h, 16, 5, fade(INK, 0.35f));
        c.box(x, y, w, h, 16, turn ? RED : INK);
        float e = c.text(SANS, 18, x + 13, y + 22, n, PAPER);
        if (!sub.empty()) c.text(SANS, 15, e + 9, y + 22, sub, fade(PAPER, 0.8f));
        const bool set = v.phase == PH_PASS && v.passed[seat];
        if (set || ((v.phase == PH_BID || v.phase == PH_TRUMP) && v.bids[seat] != BID_NONE)) {
            string b = set ? "Ready" : v.bids[seat] == BID_PASS ? "Pass" : bidName(v.bids[seat]);
            float bw = Canvas::width(SLAB, 24, b) + 28, bx = r == 2 ? x + w + 10 : r == 1 ? x : gl.vw - 20 - bw, byy = r == 2 ? y - 3 : y + 40;
            c.shadow(bx, byy + 2, bw, 38, 8, 5, fade(INK, 0.3f)); c.box(bx, byy, bw, 38, 8, PAPER);
            c.text(SLAB, 24, bx + bw / 2, byy + 27, b, !set && v.bids[seat] == BID_PASS ? GREY : INK, CENTRE);
        }
    }
    void opponents(double t) {
        for (int seat = 0; seat < 4; ++seat) {
            int r = rel(seat); if (!r) continue;
            int n = cardsLeft(shown, seat); n = std::min(n, std::max(0, int((t - dealt) / 0.07)));
            V2 p = seatSpot(r);
            for (int i = 0; i < n; ++i) {
                float o = (float(i) - float(n - 1) / 2);
                c.push();
                if (r == 2) { c.move(p.x - o * 24, p.y + std::fabs(o) * -1.2f); c.turn(PI + o * 0.03f); }
                else { c.move(p.x + (r == 1 ? -1.f : 1.f) * std::fabs(o) * 1.2f, p.y + o * 22); c.turn((r == 1 ? PI / 2 : -PI / 2) + (r == 1 ? o : -o) * 0.03f); }
                c.scale(0.55f, 0.55f);
                c.shadow(-CW / 2, -CH / 2 + 4, CW, CH, 9, 9, rgb(0x1A1408, 0.35f));
                drawCardBack(c); c.pop();
            }
        }
    }
    void scoreSheet() {
        const View& v = shown; int us = teamOf(v.me);
        size_t total = v.history.size(), rows = std::min<size_t>(total, 5), from = total - rows;
        float x = 20, y = 18, w = 226, h = 92 + std::max(1.f, float(rows)) * 25 + 8;
        paper(x, y, w, h);
        float cu = x + 120, ct = x + 184;
        c.text(SLAB, 20, cu, y + 30, "Us", INK, CENTRE); c.text(SLAB, 20, ct, y + 30, "Them", INK, CENTRE);
        c.box(x + 14, y + 40, w - 28, 1.5f, 0, INK); c.box((cu + ct) / 2 - 3, y + 12, 1.5f, h - 48, 0, fade(INK, 0.5f));
        float ry = y + 63;
        if (!rows) { c.text(SLAB, 20, cu, ry, "0", INK, CENTRE); c.text(SLAB, 20, ct, ry, "0", INK, CENTRE); }
        for (size_t i = from; i < total; ++i, ry += 25) {
            const HandResult& r = v.history[i]; bool ours = teamOf(r.bidder) == us, made = r.gain[teamOf(r.bidder)] > 0, lastRow = i + 1 == total;
            float bx = c.text(SANS, 15, x + 14, ry, bidName(r.bid), made ? GREY : RED);
            if (r.trump < 4) c.suit(r.trump, 11, bx + 8, ry - 5, r.trump == HEARTS || r.trump == DIAMONDS ? PIP_RED : GREY);
            for (int k = 0; k < 2; ++k) {
                int tm = k ? 1 - us : us; float cxx = k ? ct : cu; string s = num(r.score[tm]);
                c.text(SLAB, 20, cxx, ry, s, lastRow ? INK : GREY, CENTRE);
                if (!lastRow) { float sw = Canvas::width(SLAB, 20, s); c.box(cxx - sw / 2 - 3, ry - 7, sw + 6, 1.4f, 0, GREY); }
                if ((k == 0) == ours) c.box(cxx - 25, ry - 9, 4, 4, 2, made ? INK : RED);
            }
        }
        c.box(x + 14, y + h - 34, w - 28, 1, 0, fade(INK, 0.3f));
        c.text(SANS, 15, x + 14, y + h - 13, "First to " + std::to_string(v.target), GREY);
        c.text(SANS, 15, x + w - 14, y + h - 13, "hand " + std::to_string(v.handNo), GREY, RIGHT);
    }
    void contractCard() {
        const View& v = shown; if (v.phase == PH_PASS || v.phase == PH_BID || (v.phase == PH_TRUMP && !v.contract)) return;
        float w = 226, x = gl.vw - 20 - w, y = 18; int us = teamOf(v.me), pts[2]; pointsSoFar(v, pts);
        paper(x, y, w, 132);
        c.text(SANS, 16, x + 14, y + 27, verb(v.bidder, "bid", "bid"), GREY);
        c.text(SLAB, 34, x + 14, y + 62, bidName(v.contract), INK);
        if (v.trump < 4) { c.suit(v.trump, 38, x + w - 34, y + 36, suitColor(v.trump)); c.text(SANS, 15, x + w - 34, y + 70, "trump", GREY, CENTRE); }
        else if (v.trump == NOTRUMP) c.text(SANS, 15, x + w - 14, y + 62, "no trump", GREY, RIGHT);
        c.box(x + 14, y + 78, w - 28, 1, 0, fade(INK, 0.3f));
        bool got[2][2] = {};
        for (auto& t : tricksOf(v)) if (t.n == 4) for (int k : t.card) { if (k == FIVE_HEARTS) got[teamOf(t.winner)][0] = true; if (k == THREE_SPADES) got[teamOf(t.winner)][1] = true; }
        for (int k = 0; k < 2; ++k) {
            int tm = k ? 1 - us : us; float ox = x + 14 + float(k) * 102;
            float e = c.text(SANS, 15, ox, y + 112, k ? "Them" : "Us", GREY);
            e = c.text(SLAB, 25, e + 8, y + 114, num(pts[tm]), INK);
            if (got[tm][0]) { c.suit(HEARTS, 14, e + 11, y + 98, PIP_RED); }
            if (got[tm][1]) { c.suit(SPADES, 14, e + 11, y + 114, PIP_BLACK); }
        }
    }
    void lastTrick() {
        auto tr = tricksOf(shown);
        while (!tr.empty() && (tr.back().n < 4 || (shown.phase == PH_TRICK && int(tr.size()) * 4 == shown.nPlayed))) { bool cut = tr.back().n == 4; tr.pop_back(); if (cut) break; }
        bool can = !tr.empty() && (shown.phase == PH_PLAY || shown.phase == PH_TRICK);
        float x = gl.vw - 20, y = gl.vh - 56;
        if (button(x - 84, y, 84, 36, "Menu", PLAIN, true, 17)) menuOpen = true;
        if (button(x - 206, y, 112, 36, "Last trick", PLAIN, can, 17) || (can && keyPressed('L'))) lastOpen = !lastOpen;
        if (!can) lastOpen = false;
        if (!lastOpen) return;
        const TrickInfo& t = tr.back();
        float w = 206, h = 226, bx = x - w, by = y - h - 12;
        paper(bx, by, w, h);
        static const V2 AT[] = { { 0, 34 },{ -50, 0 },{ 0, -34 },{ 50, 0 } };
        for (int k = 0; k < 4; ++k) {
            int r = rel((t.leader + k) & 3); c.push(); c.move(bx + w / 2 + AT[r].x, by + 100 + AT[r].y); c.scale(0.6f, 0.6f);
            c.shadow(-CW / 2, -CH / 2 + 3, CW, CH, 9, 6, rgb(0x1A1408, 0.35f)); drawCardFace(c, t.card[k]); c.pop();
        }
        c.text(SANS, 16, bx + w / 2, by + h - 16, verb(t.winner, "took it", "took it"), INK, CENTRE);
    }
    //  ---- tutorial ----------------------------------------------------------
    //  Only at a table of your own: with other people it would be whispering.
    bool canCoach() const { return host && !host->listening() && joined.empty(); }
    bool coaching() const { return coachOn && canCoach(); }
    void setCoach(bool on) { coachOn = on; if (!on) coach.forget(); }
    const Advice* advice() {                                         // what to do now, once the coach has made up its mind
        const View& v = shown;
        return coaching() && lesson < 0 && v.myMove() && sentBidSeq != int(v.seq) ? coach.ask(v) : nullptr;
    }
    void point(float x, float y, float w, float h) {                 // a gold frame around the suggested button
        c.ring(x - 7, y - 7, w + 14, h + 14, 12, 4, fade(GOLD, 0.35f)); c.ring(x - 4, y - 4, w + 8, h + 8, 9, 3.5f, GOLD);
    }
    void coachPanel(const Advice* tip) {
        const View& v = shown; const bool mine = v.myMove();
        Advice told; if (tip) told = *tip; else if (mine) told.head = "Let me think..."; else told = narrate(v);
        const bool next = v.phase == PH_TRICK;
        const float x = gl.vw / 2 + 310, w = std::min(gl.vw - 78 - x, 320.f), y = 164, in = w - 32, most = seatSpot(3).y + 112 - y;
        float hs = 22, size = 16.5f, h = 0; vector<string> head; vector<vector<string>> body;
        for (;; size -= 0.5f) {                                      // long advice gets slightly smaller type
            head = Canvas::wrap(SLAB, hs, in, told.head); body.clear();
            h = 46 + float(head.size()) * 27 + (next ? 48.f : 6.f);
            for (auto& p : told.body) { body.push_back(Canvas::wrap(SANS, size, in, p)); h += float(body.back().size()) * size * 1.3f + 8; }
            if (h <= most || size <= 13) break;
        }
        paper(x, y, w, h);
        c.text(SANS, 15, x + 16, y + 25, "Coach", RED);
        float ty = y + 51;
        for (auto& l : head) { c.text(SLAB, hs, x + 16, ty, l, mine && !tip ? GREY : INK); ty += 27; }
        ty -= 2;
        for (auto& p : body) { for (auto& l : p) { c.text(SANS, size, x + 16, ty, l, INK); ty += size * 1.3f; } ty += 8; }
        if (next && (button(x + w - 100, y + h - 48, 84, 34, "Next", STRONG, true, 17) || enterPressed())) host->moveOn();
    }
    void smallCard(int id, float x, float y, bool mark = false) {
        Sprite s; s.zone = Sprite::HAND; s.face = 1; s.size = 0.68f; s.x = x; s.y = y; s.draw(c, id, 0, 0.2f, mark);
    }
    void lessonPanel() {
        const View& v = shown; V2 m = middle(); const float w = 620, h = 380, x = m.x - w / 2, y = std::max(m.y - h / 2 + 6, 20.f);
        const string pal = v.name[partner(v.me)], one = v.name[(v.me + 1) & 3], two = v.name[(v.me + 3) & 3];
        paper(x, y, w, h);
        static const char* const HEAD[] = { "You and your partner", "Taking tricks", "Ten points in every hand", "Bidding" };
        c.text(SLAB, 30, x + 32, y + 50, HEAD[lesson], INK);
        const float px_ = x + 32, pw = w - 64, py_ = y + 86, cy = y + 230;
        auto under = [&](float at, const string& s, Color col = GREY) { c.text(SANS, 16, at, cy + 73, s, col, CENTRE); };
        if (lesson == 0) {
            float ny = c.para(SANS, 18, px_, py_, pw, pal + " sits across from you and is your partner. Whatever either of you takes counts for both. " + one + " and " + two + " play against you.", INK);
            ny = c.para(SANS, 18, px_, ny + 14, pw, "On your turn, the coach on the right suggests what to do and tells you why, and the suggestion gets a gold frame. The coach only sees the cards you can see. You can always choose something else.", INK);
            c.para(SANS, 18, px_, ny + 14, pw, "The first side to 52 points wins.", INK);
        }
        else if (lesson == 1) {
            c.para(SANS, 18, px_, py_, pw, "Everyone plays one card, and the best card takes all four. If you have the suit that was led, you have to play it. The highest card of that suit wins, unless someone plays a trump.", INK);
            static const int T[] = { 8 * DIAMONDS + 2, 8 * DIAMONDS + 6, 8 * DIAMONDS + 4, 8 * CLUBS + 1 }; static const char* const N[] = { "leads", "", "", "trump, so it wins" };
            for (int i = 0; i < 4; ++i) { float at = x + w / 2 + (float(i) - 1.5f) * 118; smallCard(T[i], at, cy, i == 3); under(at, N[i], i == 3 ? INK : GREY); }
        }
        else if (lesson == 2) {
            c.para(SANS, 18, px_, py_, pw, "There are eight tricks, worth 1 point each. Two cards change that, so watch for them: try to win the 5 of hearts, and try to make the other side take the 3 of spades.", INK);
            smallCard(FIVE_HEARTS, x + w / 2 - 90, cy); under(x + w / 2 - 90, "5 more points", INK);
            smallCard(THREE_SPADES, x + w / 2 + 90, cy); under(x + w / 2 + 90, "3 points off", INK);
        }
        else {
            float ny = c.para(SANS, 18, px_, py_, pw, "Before the cards are played, everyone gets one turn to bid: how many points will your side take? The highest bidder names trump and leads the first card.", INK);
            ny = c.para(SANS, 18, px_, ny + 14, pw, "Make your bid and you score everything you took. Miss it and you lose what you bid. The other side keeps whatever they take.", INK);
            c.para(SANS, 18, px_, ny + 14, pw, "You can also bid no trump. It beats the same number with trump, and it counts double, made or missed.", INK);
        }
        c.text(SANS, 16, x + w / 2, y + h - 30, std::to_string(lesson + 1) + " of 4", GREY, CENTRE);
        if (lesson > 0 ? button(x + 32, y + h - 60, 110, 44, "Back") : link(x + 32, y + h - 56, "Skip this")) lesson = lesson > 0 ? lesson - 1 : -1;
        else if (button(x + w - 182, y + h - 60, 150, 44, lesson < 3 ? "Next" : "Start", STRONG) || enterPressed()) lesson = lesson < 3 ? lesson + 1 : -1;
    }

    void bidPanel(const Advice* tip) {
        View& v = shown; V2 m = middle(); float w = 560, h = 276, x = m.x - w / 2, y = m.y - h / 2 + 4;
        paper(x, y, w, h);
        int high = v.highBid(), hs = v.me; for (int s = 1; s <= 4; ++s) { int k = (v.dealer + s) & 3; if (high && v.bids[k] == high) hs = k; }
        c.text(SLAB, 27, x + 24, y + 40, "Your bid", INK);
        string info = high ? "High bid is " + bidName(high) + ", from " + v.name[hs] + "." : v.me == v.dealer ? "Everyone passed. You have to bid." : "No bids yet.";
        if (high && v.me == v.dealer) info += " You can take it for the same.";
        c.text(SANS, 17, x + 24, y + 66, info, GREY);
        bool open = sentBidSeq != int(v.seq);
        for (int row = 0; row < 2; ++row) {
            float ry = y + 84 + float(row) * 60;
            c.text(SANS, 17, x + 24, ry + 31, row ? "No trump" : "Trump", INK);
            int first = v.rules.minBid, n = 13 - first; float bw = 426.f / float(n);
            for (int i = 0; i < n; ++i) {
                int b = (first + i) * 2 + row;
                if (button(x + 112 + bw * float(i), ry, bw - 7, 48, std::to_string(first + i), PLAIN, open && v.legalBid(b), 21)) { client.bid(b); sentBidSeq = int(v.seq); }
                if (tip && tip->value == b) point(x + 112 + bw * float(i), ry, bw - 7, 48);
            }
        }
        if (v.legalBid(BID_PASS)) {
            if (button(x + 24, y + 212, w - 48, 44, "Pass", STRONG, open)) { client.bid(BID_PASS); sentBidSeq = int(v.seq); }
            if (tip && tip->value == BID_PASS) point(x + 24, y + 212, w - 48, 44);
        }
        else c.text(SANS, 17, x + w / 2, y + 240, "No trump counts double, made or missed.", GREY, CENTRE);
    }
    void trumpPanel(const Advice* tip) {
        V2 m = middle(); float w = 520, h = 220, x = m.x - w / 2, y = m.y - h / 2; bool open = sentBidSeq != int(shown.seq);
        paper(x, y, w, h);
        c.text(SLAB, 27, m.x, y + 42, "You took it for " + bidName(shown.contract) + ". Name trump.", INK, CENTRE);
        static const int ORDER[] = { SPADES, HEARTS, CLUBS, DIAMONDS };
        for (int i = 0; i < 4; ++i) {
            float bx = x + 24 + float(i) * 120, by = y + 66; int s = ORDER[i];
            if (button(bx, by, 112, 130, "", PLAIN, open)) { client.trump(s); sentBidSeq = int(shown.seq); }
            if (tip && tip->value == s) point(bx, by, 112, 130);
            c.suit(s, 56, bx + 56, by + 50, suitColor(s)); string n = SUIT_NAME[s]; n[0] = char(n[0] - 32);
            c.text(SANS, 17, bx + 56, by + 112, n, INK, CENTRE);
        }
    }
    //  Choosing cards to pass. The cards themselves are picked from the hand below.
    bool canPass() const { return shown.phase == PH_PASS && shown.myMove() && sentBidSeq != int(shown.seq); }
    void choose(int id) {                                            // pick a card up or put it back; the oldest pick makes room
        auto at = std::find(chosen.begin(), chosen.end(), id);
        if (at != chosen.end()) { chosen.erase(at); return; }
        if (chosen.size() >= shown.rules.pass) chosen.erase(chosen.begin());
        chosen.push_back(id);
    }
    void passPanel() {
        const View& v = shown; const V2 m = middle(); const float w = 480, h = 184, x = m.x - w / 2, y = m.y - h / 2;
        const int need = v.rules.pass, more = need - int(chosen.size()); const string pal = v.name[partner(v.me)];
        paper(x, y, w, h);
        c.text(SLAB, 27, m.x, y + 42, "Pick " + count(need, "card") + " for " + pal, INK, CENTRE);
        c.text(SANS, 17, m.x, y + 72, need == 1 ? "It goes face down. You get one back from " + pal : "They go face down. You get two back from " + pal, GREY, CENTRE);
        c.text(SANS, 17, m.x, y + 95, "once everyone has passed. Then the bidding starts.", GREY, CENTRE);
        const string label = more > 0 ? "Pick " + std::to_string(more) + (more < need ? " more" : "") : need == 1 ? "Pass this card" : "Pass these cards";
        if (button(m.x - 110, y + h - 66, 220, 46, label, STRONG, more == 0) || (more == 0 && enterPressed())) {
            u32 cards = 0; for (int id : chosen) cards |= bit(id);
            client.pass(cards); sentBidSeq = int(v.seq); picked = -1;
        }
    }
    void handPanel() {
        const View& v = shown; const HandResult& r = v.history.back(); int us = teamOf(v.me), bt = teamOf(r.bidder); bool made = r.gain[bt] > 0, over_ = v.phase == PH_OVER;
        V2 m = middle(); float w = 580, h = 312, x = m.x - w / 2, y = m.y - h / 2 + 12;
        paper(x, y, w, h);
        string side = bt == us ? "You and " + v.name[partner(v.me)] : v.name[(v.me + 1) & 3] + " and " + v.name[(v.me + 3) & 3];
        string head = over_ ? (v.winner == us ? "You and " + v.name[partner(v.me)] + " win" : v.name[(v.me + 1) & 3] + " and " + v.name[(v.me + 3) & 3] + " win") : side + (made ? " made " : " missed ") + bidName(r.bid);
        float hs = 32; while (Canvas::width(SLAB, hs, head) > w - 48) hs -= 1;
        c.text(SLAB, hs, m.x, y + 50, head, over_ && v.winner != us ? INK : made || over_ ? INK : RED, CENTRE);
        string line = over_ ? side + (made ? " made " : " missed ") + bidName(r.bid) + " on the last hand." : "Bid by " + (r.bidder == v.me ? string("you") : v.name[r.bidder]) + ", " + (r.trump < 4 ? string(SUIT_NAME[r.trump]) + " trump." : "no trump, so it counts double.");
        c.text(SANS, 18, m.x, y + 80, line, GREY, CENTRE);
        float c1 = x + 300, c2 = x + 400, c3 = x + 510, ry = y + 118;
        c.text(SANS, 16, c1, ry, "Took", GREY, CENTRE); c.text(SANS, 16, c2, ry, "Scored", GREY, CENTRE); c.text(SANS, 16, c3, ry, "Total", GREY, CENTRE);
        for (int k = 0; k < 2; ++k) {
            int tm = k ? 1 - us : us; ry += 38;
            c.box(x + 24, ry - 27, w - 48, 1, 0, fade(INK, 0.2f));
            c.text(SANS, 18, x + 32, ry, k ? v.name[(v.me + 1) & 3] + " & " + v.name[(v.me + 3) & 3] : "You & " + v.name[partner(v.me)], INK);
            c.text(SLAB, 22, c1, ry + 1, num(r.pts[tm]), INK, CENTRE); c.text(SLAB, 22, c2, ry + 1, plus(r.gain[tm]), r.gain[tm] < 0 ? RED : INK, CENTRE); c.text(SLAB, 22, c3, ry + 1, num(r.score[tm]), INK, CENTRE);
        }
        string foot;
        if (v.rules.bidToGoOut && !over_ && r.pts[1 - bt] > 0 && r.gain[1 - bt] == 0) foot = "Within 7 of the target, points only count on your own bid.";
        else if (!over_) foot = "First to " + std::to_string(v.target) + " wins.";
        c.text(SANS, 16, x + 32, y + h - 78, foot, GREY);
        if (over_) {
            bool mine = v.me == v.hostSeat;
            if (mine && (button(x + w - 222, y + h - 64, 190, 46, "Play again", STRONG) || enterPressed())) client.start();
            if (!mine) c.text(SANS, 17, x + w - 32, y + h - 36, "Waiting for " + v.name[v.hostSeat] + " to deal again.", GREY, RIGHT);
            if (button(x + 32, y + h - 64, 130, 46, "Leave", PLAIN)) { leave(); return; }
        }
        else if (v.ready[v.me]) c.text(SANS, 17, m.x, y + h - 36, "Waiting for the others.", GREY, CENTRE);
        else if (button(m.x - 105, y + h - 64, 210, 46, "Next hand", STRONG) || enterPressed()) client.ready();
    }
    void drawTable(float dt, double t) {
        View& v = shown;
        bool myTurn = v.turn == v.me, canPlay = v.phase == PH_PLAY && myTurn && t > dealt + 0.6;
        if (canCoach() && keyPressed('C')) setCoach(!coachOn);
        const Advice* tip = t > dealt + 0.6 ? advice() : nullptr;
        const int hint = tip && v.phase == PH_PLAY ? tip->value : -1;
        const u32 marks = hint >= 0 ? bit(hint) : tip && v.phase == PH_PASS ? u32(tip->value) : 0;      // framed in gold
        const bool passing = canPass() && t > dealt + 0.6 && lesson < 0;
        if (host) host->slowDown(coaching());
        opponents(t);
        scoreSheet(); contractCard();
        for (int s = 0; s < 4; ++s) if (rel(s)) plate(s);

        // trick
        auto tr = tricksOf(v);
        V2 m = middle();
        static const V2 AT[] = { { 4, 70 },{ -92, 2 },{ -4, -70 },{ 92, -2 } };
        static const float TILT[] = { 0.02f, -0.05f, -0.03f, 0.05f };
        if (!tr.empty()) for (int k = 0; k < tr.back().n; ++k) { Sprite& s = card[tr.back().card[k]]; int r = rel((tr.back().leader + k) & 3); if (s.zone == Sprite::TRICK) s.aim(m.x + AT[r].x, m.y + AT[r].y, TILT[r], 0.94f); }

        // my hand
        vector<int> hand = sortedHand(v.hand);
        int n = int(hand.size()), led = v.nPlayed & 3 && v.phase == PH_PLAY ? suitOf(v.played[v.nPlayed & ~3]) : -1, hover = -1;
        u32 legal = canPlay ? legalPlays(v.hand, led) : passing ? v.hand : 0;
        float gap = 84; V2 home = seatSpot(0);
        auto homeX = [&](int i) { return home.x + (float(i) - float(n - 1) / 2) * gap; };
        for (int i = 0; i < n; ++i) { float l = homeX(i) - CW / 2, w = i == n - 1 ? CW : gap; if (over(l, home.y - CH / 2 - 8, w, CH + 40)) hover = i; }
        if (canPlay || passing) {
            vector<int> ok; for (int x : hand) if (legal & bit(x)) ok.push_back(x);
            int at = -1; for (size_t i = 0; i < ok.size(); ++i) if (ok[i] == picked) at = int(i);
            int k = int(ok.size());
            if (keyPressed(KEY_RIGHT)) picked = ok[size_t((at + 1) % k)];
            if (keyPressed(KEY_LEFT))  picked = ok[size_t(at < 0 ? k - 1 : (at + k - 1) % k)];
            if (hover >= 0) picked = -1;
        }
        u32 out = v.phase == PH_PASS ? v.gave : 0;                   // cards on their way to my partner
        if (v.phase == PH_PASS && !out) for (int id : chosen) out |= bit(id);
        const u32 fresh = out | (v.phase == PH_BID || v.phase == PH_TRUMP ? v.got : 0);
        int send = -1;
        for (int i = 0; i < n; ++i) {
            Sprite& s = card[hand[size_t(i)]]; float o = float(i) - float(n - 1) / 2;
            bool ok = legal & bit(hand[size_t(i)]), up = ok && (hover == i || picked == hand[size_t(i)]);
            if (hint >= 0 && hover < 0 && picked < 0 && hand[size_t(i)] == hint) up = true;
            s.aim(homeX(i), home.y + o * o * 1.3f - (out & bit(hand[size_t(i)]) ? 30.f : up ? (passing ? 10.f : 22.f) : 0.f), o * 0.022f, 1);
            float l = homeX(i) - CW / 2, w = i == n - 1 ? CW : gap;
            if (ok && clicked(l, home.y - CH / 2 - 8, w, CH + 40)) send = hand[size_t(i)];
        }
        if (canPlay && picked >= 0 && (enterPressed() || keyPressed(' '))) send = picked;
        if (passing) {
            if (send < 0 && picked >= 0 && (keyPressed(' ') || (chosen.size() < v.rules.pass && enterPressed()))) send = picked;
            if (send >= 0) choose(send);
            send = -1;
        }
        if (send >= 0 && sentBidSeq != int(v.seq)) { sentBidSeq = int(v.seq); client.play(send); }

        for (auto& s : card) s.step(dt, t);
        vector<int> order; for (int i = 0; i < 32; ++i) if (card[i].zone == Sprite::TRICK || card[i].zone == Sprite::GONE) order.push_back(i);
        std::sort(order.begin(), order.end(), [&](int a, int b) { return card[a].order < card[b].order; });
        for (int i : order) card[i].draw(c, i, 0, 0.3f);
        for (int i = 0; i < n; ++i) { int id = hand[size_t(i)]; bool ok = legal & bit(id); if (t >= card[id].wait) card[id].draw(c, id, canPlay && !ok ? 0.42f : 0.f, ok && (hover == i || picked == id) ? 1.f : 0.f, (marks & bit(id)) != 0, (fresh & bit(id)) != 0); }

        string say = caption; bool mineNow = false;
        if (say.empty()) {
            if (v.phase == PH_PLAY) { mineNow = myTurn; say = myTurn ? (led < 0 ? "Your lead" : "Your turn") : "Waiting for " + v.name[v.turn]; }
            else if (v.phase == PH_PASS && !v.myMove()) say = "Waiting for everyone to pass";
            else if (v.phase == PH_BID && !myTurn) say = "Waiting for " + v.name[v.turn] + " to bid";
            else if (v.phase == PH_TRUMP && !myTurn) say = v.name[v.turn] + " is naming trump";
        }
        if (t < giftUntil && v.got && v.phase == PH_BID) say = v.name[partner(v.me)] + " passed you " + cardList(v.got) + (myTurn ? ". Your bid" : "");
        if (!say.empty()) {
            float w = Canvas::width(SANS, 18, say) + 32, y = home.y - CH / 2 - 52;
            c.shadow(home.x - w / 2, y + 2, w, 32, 16, 5, fade(INK, 0.3f)); c.box(home.x - w / 2, y, w, 32, 16, mineNow ? RED : PAPER);
            c.text(SANS, 18, home.x, y + 22, say, mineNow ? PAPER : INK, CENTRE);
        }
        if (v.me == v.dealer && v.phase <= PH_PLAY) { c.box(home.x - 352, home.y - CH / 2 - 50, 84, 28, 14, INK); c.text(SANS, 15, home.x - 310, home.y - CH / 2 - 31, "You deal", PAPER, CENTRE); }
        int people = 0; for (u8 k : v.kind) people += k == SEAT_HUMAN;
        if (people > 1 || !joined.empty()) drawChat(24, gl.vh - 220, 220, 200, 6, false);
        lastTrick();
        bool settled = t > dealt + 0.9;
        if (coaching() && lesson < 0 && t > dealt + 0.6) coachPanel(tip);
        if (v.phase == PH_BID && myTurn && settled && lesson < 0) bidPanel(tip);
        if (v.phase == PH_TRUMP && myTurn) trumpPanel(tip);
        if (passing) passPanel();
        if (v.phase == PH_HAND || v.phase == PH_OVER) handPanel();
    }
    void veil() { c.box(0, 0, gl.vw, gl.vh, 0, rgb(0x1A1611, 0.5f)); }

    // ---- one frame ----------------------------------------------------------
    void typeKeys() {
        for (int& k : keys) {
            if (k == 27) {
                if (focus != F_NONE) focus = F_NONE;
                else if (screen == SC_TABLE) { if (client.haveView && client.v.phase != PH_LOBBY) menuOpen = !menuOpen; }
                else if (screen == SC_RULES) screen = back;
                else if (screen != SC_MENU) go(SC_MENU);
                k = 0; continue;
            }
            if (focus == F_NONE) {
                if ((k == 't' || k == 'T') && screen == SC_TABLE && client.haveView && !menuOpen) { focus = F_CHAT; typed.clear(); k = 0; }
                if (k == 'f' || k == 'F') { full = !full; if (full) glutFullScreen(); else glutLeaveFullScreen(); k = 0; }
                continue;
            }
            size_t most = focus == F_NAME ? NAME_MAX_LEN : focus == F_ADDRESS ? 80 : 120;
            if (k == 8 || k == 127) { if (!typed.empty()) typed.pop_back(); }
            else if (k == 13) {
                if (focus == F_CHAT) { if (typed.empty()) focus = F_NONE; else { client.say(typed); typed.clear(); } }
                else if (focus == F_ADDRESS) { commitField(); continue; }         // leave Enter for the Join button
                else commitField();
            }
            else if (k >= 32 && k < 127 && typed.size() < most) typed += char(k);
            k = 0;
        }
    }
    void frame() {
        double t = now(); float dt = float(std::min(t - last, 0.1)); last = t;
        if (host && !(lesson >= 0 && client.haveView)) host->update();       // the game waits for the introduction
        finder.update();
        if (client.update()) { follow(client.v); wake(2.5); }
        typeKeys();
        if (pressed && focus != F_NONE) { if (focus == F_CHAT) focus = F_NONE; else commitField(); }

        c.shapes.clear(); c.stack.clear(); c.t = Canvas::T();
        bool table = screen == SC_TABLE && client.haveView && client.v.phase != PH_LOBBY;
        int scene = table ? 1 : screen == SC_MENU ? 0 : screen == SC_RULES ? 3 : 2;
        gl.backdrop(scene, [&](Canvas& b) { embroider(b, scene); });
        live = true;
        switch (screen) {
        case SC_MENU:  drawMenu(); break;
        case SC_SOLO:  drawSetup(false); break;
        case SC_HOST:  drawSetup(true); break;
        case SC_JOIN:  drawJoin(); break;
        case SC_RULES: drawRules(); break;
        case SC_TABLE: {
            bool lost = !client.lost.empty();
            live = !menuOpen && !lost && lesson < 0;
            if (!client.haveView) { if (!lost) c.text(SLAB, 30, gl.vw / 2, gl.vh / 2, "Taking a seat...", INK, CENTRE); }
            else if (client.v.phase == PH_LOBBY) drawLobby();
            else drawTable(dt, t);
            live = !menuOpen && !lost;
            if (screen == SC_TABLE && lesson >= 0 && client.haveView) lessonPanel();
            live = true;
            if (screen != SC_TABLE) break;
            if (lost) drawLost();
            else if (menuOpen) drawPause();
            break;
        }
        }
        if (screen == SC_JOIN && dialer.job) wake(1);
        gl.shapes(c);
        glutSwapBuffers();
        pressed = released = false; keys.clear();
    }
    void drawPause() {
        const float more = canCoach() ? 64.f : 0.f;
        veil(); float w = 320, x = gl.vw / 2 - w / 2, y = gl.vh / 2 - 130 - more / 2;
        paper(x, y, w, 244 + more);
        if (button(x + 30, y + 30, w - 60, 50, "Keep playing", STRONG)) menuOpen = false;
        if (button(x + 30, y + 94, w - 60, 50, "How to play")) { back = SC_TABLE; screen = SC_RULES; }
        if (more > 0 && button(x + 30, y + 158, w - 60, 50, coachOn ? "Turn the coach off" : "Turn the coach on")) { setCoach(!coachOn); menuOpen = false; }
        if (button(x + 30, y + 158 + more, w - 60, 50, host && host->listening() ? "Close the table" : "Leave the game")) leave();
    }
    void drawLost() {
        veil(); float w = 520, x = gl.vw / 2 - w / 2, y = gl.vh / 2 - 100;
        paper(x, y, w, 190);
        c.text(SLAB, 28, gl.vw / 2, y + 50, "Disconnected", INK, CENTRE);
        c.text(SANS, 18, gl.vw / 2, y + 84, client.lost, INK, CENTRE);
        bool again = !joined.empty();
        if (again && button(x + 30, y + 118, 220, 48, "Try again", STRONG)) { u64 keep = client.token; string to = joined; client.close(); client.lost.clear(); haveShown = false; go(SC_JOIN); client.token = keep; address = to; dial(to); return; }
        if (button(again ? x + 270 : x + 150, y + 118, 220, 48, "Main menu")) leave();
    }
    void embroider(Canvas& b, int scene) const {
        float w = gl.vw, h = gl.vh;
        if (scene == 0 || scene == 2) {                              // a wide band along the bottom
            float cell = scene == 0 ? 5 : 3, bw = 34 * cell, y = h - 25 * cell - (scene == 0 ? 8.f : 6.f);
            int n = int(w / bw) + 3; float x0 = w / 2 - float(n / 2) * bw - 8.5f * cell;
            for (int i = 0; i < n; ++i) b.stitch(CH_BAND, x0 + float(i) * bw, y, cell);
            return;
        }
        if (scene != 1) return;
        V2 m = middle(); const float cell = 3.6f; const int nx = 18, ny = 10;   // a frame around the play
        float fw = float(nx * 8) * cell, fh = float(ny * 8) * cell, t = 11 * cell, x = m.x - fw / 2, y = m.y - fh / 2;
        for (int i = 0; i < nx; ++i) for (float at : { y - t, y + fh }) b.stitch(CH_ROW, x + float(i * 8) * cell, at, cell);
        for (int i = 0; i < ny; ++i) for (float at : { x - t, x + fw }) b.stitch(CH_COL, at, y + float(i * 8) * cell, cell);
        for (float cx : { x - t, x + fw }) for (float cy : { y - t, y + fh }) b.stitch(CH_CORNER, cx, cy, cell);
    }
    void wake(double s) { busyUntil = std::max(busyUntil, now() + s); }
};

static App* app = nullptr;

static void onMouse(int b, int state, int x, int y) {
    if (b != GLUT_LEFT_BUTTON) return;
    app->mx = float(x) / app->gl.scale; app->my = float(y) / app->gl.scale;
    if (state == GLUT_DOWN) { app->down = app->pressed = true; app->px = app->mx; app->py = app->my; }
    else { app->down = false; app->released = true; }
    app->wake(1.5);
}
static void onMove(int x, int y) { app->mx = float(x) / app->gl.scale; app->my = float(y) / app->gl.scale; app->wake(1); }
static void onKey(unsigned char k, int, int) { app->keys.push_back(k == '\n' ? 13 : k); app->wake(1.5); }
static void onSpecial(int k, int, int) {
    if (k == GLUT_KEY_LEFT) app->keys.push_back(KEY_LEFT);
    if (k == GLUT_KEY_RIGHT) app->keys.push_back(KEY_RIGHT);
    if (k == GLUT_KEY_F11) app->keys.push_back(app->focus == F_NONE ? 'f' : 0);
    app->wake(1.5);
}
//  Full speed while things move; a few times a second when the table is still.
static void onTimer(int) {
    static int skipped = 0;
    if (app->quitting) { glutLeaveMainLoop(); return; }
    bool busy = now() < app->busyUntil || app->down || app->focus != F_NONE;
    if (busy || ++skipped >= 4) { skipped = 0; app->frame(); }
    glutTimerFunc(busy ? 12 : 16, onTimer, 0);
}

// ============================================================================
//  6. SELF-TEST  (./Three-Spot --selftest)
// ============================================================================

static int failures = 0;
static void check(bool ok, const char* what) { std::printf("  %s  %s\n", ok ? "ok  " : "FAIL", what); std::fflush(stdout); if (!ok) ++failures; }

//  Plain exhaustive search with no shortcuts, to check the fast one against.
static int bruteForce(u32 h[4], int n, int seat, int led, int best, int bestSeat, int pot, int trump) {
    if (n == 4) { int p = teamOf(bestSeat) ? 0 : pot + 1; return h[0] | h[1] | h[2] | h[3] ? p + bruteForce(h, 0, bestSeat, -1, -1, -1, 0, trump) : p; }
    u32 legal = legalPlays(h[seat], led); bool mx = !teamOf(seat); int v = mx ? -99 : 99;
    for (int c = 0; c < 32; ++c) if (legal & bit(c)) {
        h[seat] &= ~bit(c); bool w = best < 0 || beats(c, best, trump);
        int r = bruteForce(h, n + 1, (seat + 1) & 3, n ? led : suitOf(c), w ? c : best, w ? seat : bestSeat, pot + cardPoints(c), trump);
        h[seat] |= bit(c); v = mx ? std::max(v, r) : std::min(v, r);
    }
    return v;
}
static int selfTest() {
    std::printf("Rules\n");
    {
        check(beats(THREE_SPADES, 31, SPADES) && !beats(THREE_SPADES, 31, HEARTS), "the 3 of spades trumps an ace only when spades are trump");
        check(beats(9, FIVE_HEARTS, NOTRUMP) && !beats(FIVE_HEARTS, 9, NOTRUMP), "the 5 of hearts is the lowest heart");
        int sum = 8; for (int i = 0; i < 32; ++i) sum += cardPoints(i);
        check(sum == 10, "ten points in a hand");
        Rules r; int g[2];
        auto score = [&](int bid, int p0, int s0, int s1, int target) { int p[2] = { p0, 10 - p0 }, s[2] = { s0, s1 }; scoreHand(r, bid, 0, p, s, target, g); return std::make_pair(g[0], g[1]); };
        check(score(14, 8, 0, 0, 52) == std::make_pair(8, 2), "made 7 scores what was taken");
        check(score(14, 6, 0, 0, 52) == std::make_pair(-7, 4), "missed 7 loses 7");
        check(score(17, 9, 0, 0, 52) == std::make_pair(18, 1), "made 8 no scores double");
        check(score(17, 7, 0, 0, 52) == std::make_pair(-16, 3), "missed 8 no loses double");
        check(score(14, 8, 0, 45, 52).second == 0 && score(14, 8, 0, 44, 52).second == 2 && score(14, 12, 0, 45, 52).second == -2, "bid to go out: no points at 45, but they can still go down");
        View v; v.dealer = v.me = 3; v.bids[0] = 14; v.bids[1] = 0; v.bids[2] = 0;
        bool a = v.legalBid(14) && v.legalBid(15) && !v.legalBid(13) && v.legalBid(0);
        v.bids[0] = 0; bool b = !v.legalBid(0) && v.legalBid(12);
        v.dealer = 0; v.bids[0] = BID_NONE; v.bids[1] = 15; v.bids[2] = 0; bool c = !v.legalBid(15) && v.legalBid(16);
        check(a && b && c, "dealer may equal the bid, must bid if all pass; others must go higher");
    }
    std::printf("Passing\n");
    {
        std::mt19937_64 r(11); bool ok = true, open = true, strict = true;
        for (int k = 0; k < 200; ++k) {
            const int n = k % 3; Game g(r()); g.v.rules.pass = u8(n); g.start();
            if (!n) { open &= g.v.phase == PH_BID; continue; }
            open &= g.v.phase == PH_PASS;
            u32 before[4], gave[4]; for (int s = 0; s < 4; ++s) before[s] = g.hands[s];
            const u32 seq = g.v.seq;
            for (int i = 0; i < 4; ++i) {
                const int s = (i + k) & 3; auto all = passChoices(before[s], n); gave[s] = all[r() % all.size()];
                strict &= !g.pass(s, 0) && !g.pass(s, before[(s + 1) & 3] & (0u - before[(s + 1) & 3])) && !g.pass(s, before[s]) && !g.bid(s, 14) && !g.play(s, lowBit(before[s]));
                strict &= g.pass(s, gave[s]) && (i == 3 || (!g.pass(s, gave[s]) && g.v.seq == seq && !g.viewFor(partner(s)).got && g.hands[s] == before[s]));
            }
            open &= g.v.phase == PH_BID && g.v.turn == ((g.v.dealer + 1) & 3);
            for (int s = 0; s < 4; ++s) { const int p = partner(s); ok &= g.hands[s] == ((before[s] & ~gave[s]) | gave[p]) && bits(g.hands[s]) == 8 && g.viewFor(s).got == gave[p] && g.viewFor(s).gave == gave[s]; }
        }
        check(open, "passing comes before the bidding, and not at all when it is set to 0");
        check(strict, "only the right number of your own cards, once, and nothing is shown early");
        check(ok, "partners end up with each other's cards");
    }
    std::printf("Computer players\n");
    {
        std::mt19937_64 r(7); Solver s; bool same = true;
        for (int i = 0; i < 400 && same; ++i) {
            Game g(r()); g.deal(); int keep = 2 + int(r() % 3), t = int(r() % 5), l = int(r() % 4);
            for (u32& h : g.hands) while (bits(h) > keep) h &= ~bit(int(r() % 32));
            s.set(g.hands, t); same = s.solve(l) == bruteForce(g.hands, 0, l, -1, -1, -1, 0, t);
        }
        check(same, "fast solver agrees with exhaustive search on 400 endings");
        Brain b(3); int wins = 0, games = 12; bool legal = true, finished = true;
        for (int k = 0; k < games && legal; ++k) {
            Game g(1000 + u64(k / 2)); g.v.rules.pass = u8(k / 2 % 3); g.start(); int guard = 0;
            while (g.v.phase != PH_OVER && legal && ++guard < 20000) {
                if (g.v.phase == PH_TRICK) { g.gatherTrick(); continue; }
                if (g.v.phase == PH_HAND) { g.nextHand(); continue; }
                int seat = g.waitingOn(), x = b.decide(g.viewFor(seat), teamOf(seat) == (k & 1) ? 1 : 0).value;
                legal = g.act(seat, x);
            }
            finished &= g.v.phase == PH_OVER; wins += g.v.winner == (k & 1);
        }
        check(legal && finished, "full matches with only legal bids and plays");
        std::printf("        Medium beat Easy in %d of %d matches\n", wins, games);
        check(wins * 2 > games, "Medium is stronger than Easy");
    }
    std::printf("Coach\n");
    {
        std::mt19937_64 q(21); Brain b(4); b.teach = true; bool legal = true, full = true, honest = true; int claims = 0;
        for (int k = 0; k < 18 && legal; ++k) {
            Game g(q()); g.v.rules.pass = u8(k / 3 % 3); g.start(); for (int i = 0; i < 4; ++i) g.v.name[i] = AI_NAMES[i];
            while (legal && g.v.phase != PH_HAND && g.v.phase != PH_OVER) {
                for (int s = 0; s < 4; ++s) if (s != g.waitingOn() || g.v.phase == PH_TRICK) { Advice n = narrate(g.viewFor(s)); full &= !n.head.empty() && !n.body.empty(); }
                if (g.v.phase == PH_TRICK) { g.gatherTrick(); continue; }
                const int seat = g.waitingOn(); const View v = g.viewFor(seat);
                const Advice o = advise(v, b.decide(v, k % 3 ? 0 : 1)); full &= !o.head.empty() && !o.body.empty();
                if (v.phase == PH_PLAY) {                            // hold "can't be beaten" against the real cards
                    string all; for (auto& x : o.body) all += x;
                    const bool never = all.find("other side can't beat it") != string::npos || all.find("has this trick won") != string::npos, trumpOnly = all.find("Only a trump can") != string::npos;
                    if (never || trumpOnly) {
                        ++claims; int led = g.ledSuit(), top = o.value;
                        if (led >= 0) { const TrickInfo t = tricksOf(v).back(); int best = t.card[(t.winner - t.leader) & 3]; if (!beats(top, best, v.trump)) top = best; }
                        else led = suitOf(top);
                        for (int i = (v.nPlayed & 3) + 1; i < 4; ++i) {
                            int s = (seat + i - (v.nPlayed & 3)) & 3; if (teamOf(s) == teamOf(seat)) continue;
                            for (int x = 0; x < 32; ++x) if ((legalPlays(g.hands[s], led) & bit(x)) && beats(x, top, v.trump) && (never || suitOf(x) == suitOf(top))) honest = false;
                        }
                    }
                }
                legal = g.act(seat, o.value);
            }
        }
        check(legal, "the coach only suggests legal bids and plays");
        check(full, "the coach always has something to say");
        check(honest && claims > 20, "when the coach says a card can't be beaten, it can't");
    }
    std::printf("Network\n");
    {
        PACE = 0; netStart();
        Host h; Rules r; r.pass = 2; h.configure(r, 0);
        bool up = h.open(15253); check(up, "host opens a port");
        if (!up) return 1;
        Brain b(9);
        struct P { Client c; Dialer d; u32 acted = ~0u; bool leak = false; } p[4];
        p[0].c.attach(h.attachLocal("Host"));
        auto connect = [&](P& x, const string& n) {
            x.d.start("127.0.0.1:" + std::to_string(h.port())); sock_t s = NO_SOCK; string e; double t = now();
            while (now() - t < 5) { h.update(); if (x.d.poll(s, e)) break; std::this_thread::sleep_for(std::chrono::milliseconds(1)); }
            if (s != NO_SOCK) x.c.attachSocket(s, n);
            return s != NO_SOCK;
            };
        auto turn = [&](double seconds, auto until) {
            double t = now();
            while (now() - t < seconds) {
                h.update();
                for (P& x : p) {
                    x.c.update(); const View& v = x.c.v;
                    if (!x.c.haveView || !x.c.conn) continue;
                    if (v.phase != PH_LOBBY && (v.hand != h.peek().hands[v.me] || (v.gave & ~h.peek().given[v.me]) || v.got != h.peek().received[v.me]) && v.seq == h.peek().v.seq) x.leak = true;
                    if (v.phase == PH_HAND && !v.ready[v.me]) x.c.ready();
                    if (v.myMove() && x.acted != v.seq) {
                        x.acted = v.seq; int k = b.decide(v, 0).value;
                        if (v.phase == PH_BID) x.c.bid(k); else if (v.phase == PH_TRUMP) x.c.trump(k); else if (v.phase == PH_PASS) x.c.pass(u32(k)); else { x.c.play(k); x.c.play(k); }
                    }
                }
                if (until()) return true;
            }
            return false;
            };
        check(connect(p[1], "Olga") && connect(p[2], "Olga") && connect(p[3], "Nestor"), "three players connect");
        check(turn(3, [&] { return p[1].c.haveView && p[2].c.haveView && p[3].c.haveView && p[0].c.v.kind[1] == SEAT_HUMAN && p[0].c.v.kind[2] == SEAT_HUMAN && p[0].c.v.kind[3] == SEAT_HUMAN; }), "everyone is seated");
        check(p[1].c.v.name[p[1].c.v.me] != p[2].c.v.name[p[2].c.v.me], "two people called Olga get different names");
        p[1].c.start(); turn(0.1, [] { return false; });
        check(p[0].c.v.phase == PH_LOBBY, "only the host can deal");
        p[0].c.start();
        check(turn(10, [&] { return p[3].c.v.handNo >= 2 && p[3].c.v.nPlayed > 5; }), "a hand is played over the network");
        int seat = p[2].c.v.me; u64 tok = p[2].c.token; string nm = p[2].c.v.name[seat];
        p[2].c.close();
        check(turn(10, [&] { return p[0].c.v.kind[seat] == SEAT_AWAY && p[0].c.v.handNo >= 4; }), "a player drops out and the computer plays on");
        p[2].c.token = tok; p[2].acted = ~0u;
        check(connect(p[2], "Someone") && turn(5, [&] { return p[2].c.haveView && p[2].c.v.me == seat; }), "they come back to the same seat");
        {                                                            // rubbish on the wire
            std::mt19937 q(5); bool ok = true;
            for (int i = 0; i < 40; ++i) {
                sock_t s = NO_SOCK; string e; Dialer d; d.start("127.0.0.1:" + std::to_string(h.port())); double t = now();
                while (now() - t < 3 && !d.poll(s, e)) h.update();
                if (s == NO_SOCK) { ok = false; break; }
                string junk; for (int k = 0; k < 200; ++k) junk += char(q()); ::send(s, junk.data(), int(junk.size()), MSG_NOSIGNAL);
                for (int k = 0; k < 5; ++k) h.update();
                closeSock(s);
            }
            for (int i = 0; i < 20000; ++i) { string m = packView(h.peek().viewFor(1)); for (int k = 0; k < 3; ++k) m[q() % m.size()] = char(q()); if (q() % 3 == 0) m.resize(q() % m.size()); Reader rd(m); rd.r8(); View v; if (unpackView(rd, v)) { tricksOf(v); cardsLeft(v, 2); } }
            check(ok && p[1].c.conn && p[0].c.conn, "junk data does not disturb the table");
        }
        check(turn(30, [&] { return p[1].c.v.phase == PH_OVER; }), "the match finishes");
        bool same = true, leak = false; for (P& x : p) { same &= x.c.v.score[0] == p[0].c.v.score[0] && x.c.v.winner == p[0].c.v.winner; leak |= x.leak; }
        check(same, "everyone sees the same result");
        check(!leak, "each player was only ever sent their own cards");
        P extra; check(connect(extra, "Late"), "a fifth person knocks"); double t = now();
        while (now() - t < 2 && extra.c.lost.empty()) { h.update(); extra.c.update(); for (P& x : p) x.c.update(); }
        check(extra.c.lost == "That table is full.", "and is told the table is full");
    }
    std::printf(failures ? "\n%d checks failed\n" : "\nAll checks passed\n", failures);
    return failures ? 1 : 0;
}

// ============================================================================
//  7. MAIN
// ============================================================================

static void smoothSwaps() {                                          // wait for the screen refresh where we can
#if defined(_WIN32)
    typedef BOOL(WINAPI* Fn)(int);
    if (auto f = reinterpret_cast<Fn>(reinterpret_cast<void*>(glutGetProcAddress("wglSwapIntervalEXT")))) f(1);
#else
    typedef int (*Fn)(unsigned);
    if (auto f = reinterpret_cast<Fn>(glutGetProcAddress("glXSwapIntervalMESA"))) f(1);
#endif
}

int main(int argc, char** argv) {
    string name, join; int pass = 0; bool solo = false, tutorial = false, hosting = false, full = false; int port = DEFAULT_PORT, w = 1280, h = 720;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i]; auto next = [&]() -> string { return i + 1 < argc ? argv[++i] : ""; };
        if (a == "--selftest") return selfTest();
        else if (a == "--solo") solo = true;
        else if (a == "--tutorial") tutorial = true;
        else if (a == "--host") hosting = true;
        else if (a == "--join") join = next();
        else if (a == "--name") name = next();
        else if (a == "--port") { int p = atoi(next().c_str()); if (p > 0 && p < 65530) port = p; }
        else if (a == "--pass") pass = std::clamp(atoi(next().c_str()), 0, PASS_MAX);
        else if (a == "--size") { int x = 0, y = 0; if (std::sscanf(next().c_str(), "%dx%d", &x, &y) == 2 && x >= 320 && y >= 200) { w = x; h = y; } }
        else if (a == "--fullscreen") full = true;
        else if (a == "--help" || a == "-h") {
            std::puts("Three-Spot [--solo | --tutorial | --host | --join address[:port]] [--name NAME] [--port N] [--pass 0-2] [--size WxH] [--fullscreen] [--selftest]");
            return 0;
        }
    }
    netStart();

    glutInit(&argc, argv);
    glutInitContextVersion(4, 3);
    glutInitContextProfile(GLUT_CORE_PROFILE);
    glutInitContextFlags(GLUT_FORWARD_COMPATIBLE);
    glutInitDisplayMode(GLUT_DOUBLE | GLUT_RGBA);
    glutInitWindowSize(w, h);
    glutSetOption(GLUT_ACTION_ON_WINDOW_CLOSE, GLUT_ACTION_GLUTMAINLOOP_RETURNS);
    if (!glutCreateWindow("Three-Spot")) fail("Couldn't open a window.");

    glewExperimental = GL_TRUE;
    GLenum err = glewInit();
#ifdef GLEW_ERROR_NO_GLX_DISPLAY
    if (err == GLEW_ERROR_NO_GLX_DISPLAY) err = GLEW_OK;             // harmless on Wayland
#endif
    if (err != GLEW_OK) fail(string("GLEW: ") + reinterpret_cast<const char*>(glewGetErrorString(err)));
    while (glGetError() != GL_NO_ERROR) {}                           // GLEW can leave one behind
    GLint major = 0, minor = 0; glGetIntegerv(GL_MAJOR_VERSION, &major); glGetIntegerv(GL_MINOR_VERSION, &minor);
    if (major * 10 + minor < 43) fail("This game needs OpenGL 4.3. This computer offers " + std::to_string(major) + "." + std::to_string(minor) + ".");

    auto game = std::make_unique<App>();
    app = game.get();
    const char* user = std::getenv("USER"); if (!user) user = std::getenv("USERNAME");
    string n = cleanText(!name.empty() ? name : user ? user : "", NAME_MAX_LEN);
    if (!n.empty()) { n[0] = char(std::toupper(u8(n[0]))); app->name = n; }
    app->port = port; app->rules.pass = u8(pass);
    app->gl.init();
    app->gl.resize(glutGet(GLUT_WINDOW_WIDTH), glutGet(GLUT_WINDOW_HEIGHT));
    smoothSwaps();
    if (full) { app->full = true; glutFullScreen(); }
    if (tutorial) app->openTable(false, true);
    else if (solo) app->openTable(false);
    else if (hosting) { app->openTable(true); if (app->screen != SC_TABLE) app->screen = SC_HOST; }
    else if (!join.empty()) { app->address = join; app->go(SC_JOIN); app->dial(join); }

    glutDisplayFunc([] { app->wake(0.3); });
    glutReshapeFunc([](int x, int y) { app->gl.resize(x, y); app->wake(0.5); });
    glutMouseFunc(onMouse);
    glutMotionFunc(onMove);
    glutPassiveMotionFunc(onMove);
    glutKeyboardFunc(onKey);
    glutSpecialFunc(onSpecial);
    glutTimerFunc(10, onTimer, 0);
    app->wake(3);
    glutMainLoop();
    return 0;
}