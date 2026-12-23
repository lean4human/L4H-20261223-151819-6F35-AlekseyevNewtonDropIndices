import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit072Part00 {q : ℕ} (hlo : 446296790519814650 ≤ q) (hhi : q < 446296790519814656) :
    alekseyevHit q 64 := by
  have h : checkWindow 64 446296790519814650 446296790519814656 [
    ⟨446296790519814650, 446296790519814650, 64⟩,
    ⟨446296790519814651, 446296790519814651, 64⟩,
    ⟨446296790519814652, 446296790519814654, 64⟩,
    ⟨446296790519814655, 446296790519814655, 64⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block072 : Segment := ⟨446296790519814650, 446296790519814655, 64⟩

theorem valid072 : validSegment block072 := by
  intro q hlo hhi
  change 446296790519814650 ≤ q at hlo
  change q ≤ 446296790519814655 at hhi
  change alekseyevHit q 64
  exact hit072Part00 (by omega) (by omega)

end NewtonInterval
