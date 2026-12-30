// Test-only replacement for ordinary array new/delete in the single-threaded audit.
// Generation numbers distinguish reuse of a freed address.
#include <cstdlib>
#include <new>
#include <map>
#include <vector>
namespace payloadProbe {
struct Allocation { void *base; size_t bytes, serial; Allocation *next; };
static Allocation *live;
static size_t serial;
static size_t identify(void *p, size_t bytes) {
    for (Allocation *a = live; a; a = a->next)
        if (a->base == p && a->bytes >= bytes) return a->serial;
    std::abort();
}
}
void *operator new[](size_t n) {
    using namespace payloadProbe;
    void *p = std::malloc(n ? n : 1);
    void *record = std::malloc(sizeof(Allocation));
    if (!p || !record) {
        std::free(p); std::free(record); throw std::bad_alloc();
    }
    if (serial == static_cast<size_t>(-1)) std::abort();
    live = new(record) Allocation{p,n,++serial,live};
    return p;
}
void operator delete[](void *p) noexcept {
    using namespace payloadProbe;
    if (!p) return;
    Allocation **link = &live;
    while (*link && (*link)->base != p) link = &(*link)->next;
    if (!*link) std::abort();
    Allocation *old = *link;
    *link = old->next;
    std::free(old); std::free(p);
}
namespace payloadProbe {
struct Snapshot { size_t table; int count, width; std::map<size_t,int> ids; };
static std::map<AbstractActor*,Snapshot> owners;
static void check(AbstractActor *a, bool first) {
    int n = a->maxQueueLength, w = a->maxParamLength;
    if (n < 0 || w < 0) std::abort();
    size_t table = identify(a->paramQueue, (n ? n : 1) * sizeof(*a->paramQueue));
    if (first && !owners.emplace(a, Snapshot{table,n,w,{}}).second) std::abort();
    Snapshot &s = owners.at(a);
    if (s.table != table || s.count != n || s.width != w) std::abort();
    std::vector<int> order;
    if (!n && a->paramQueue[0]) std::abort();
    for (int i=0; i<n; ++i) {
        if (!w) { if (a->paramQueue[i]) std::abort(); continue; }
        size_t id = identify(a->paramQueue[i], w);
        if (first && !s.ids.emplace(id,i).second) std::abort();
        order.push_back(s.ids.at(id));
    }
    std::fprintf(stderr, "PAYLOAD %d %d %d", first, n, w);
    for (int id : order) std::fprintf(stderr, " %d", id);
    std::fprintf(stderr, "\n");
}
struct Scope {
    AbstractActor *actor;
    explicit Scope(AbstractActor *a) : actor(a) {
        std::fprintf(stderr, "SCOPE enter %u\n", static_cast<unsigned>(a->myID));
        check(a,false);
    }
    ~Scope() {
        check(actor,false);
        std::fprintf(stderr, "SCOPE exit %u\n", static_cast<unsigned>(actor->myID));
    }
};
}
