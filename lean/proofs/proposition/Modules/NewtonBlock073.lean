import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit073Part00 {q : ℕ} (hlo : 446296790519814656 ≤ q) (hhi : q < 446296790519814664) :
    alekseyevHit q 63 := by
  have h : checkWindow 63 446296790519814656 446296790519814664 [
    ⟨446296790519814656, 446296790519814661, 63⟩,
    ⟨446296790519814662, 446296790519814662, 63⟩,
    ⟨446296790519814663, 446296790519814663, 63⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block073 : Segment := ⟨446296790519814656, 446296790519814663, 63⟩

theorem valid073 : validSegment block073 := by
  intro q hlo hhi
  change 446296790519814656 ≤ q at hlo
  change q ≤ 446296790519814663 at hhi
  change alekseyevHit q 63
  exact hit073Part00 (by omega) (by omega)

end NewtonInterval
