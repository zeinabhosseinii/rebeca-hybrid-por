import JournalActorBytes
namespace ActorByteTemplate
open AriaActorBytes
def template := include_str "Actor.vm"
def twoFields := include_str "TwoRefs.cpp"
def templateCode := checked_slices (source := template) (count := 1) (by native_decide)
def repeatedCode := checked_slices (source := twoFields) (count := 2) (by native_decide)
example : matchesSource twoFields 1 = false := by native_decide
end ActorByteTemplate
