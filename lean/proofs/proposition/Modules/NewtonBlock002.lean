import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit002Part00 {q : ℕ} (hlo : 3 ≤ q) (hhi : q < 4) :
    alekseyevHit q 2 := by
  have h : checkWindow 2 3 4 [
    ⟨3, 3, 2⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block002 : Segment := ⟨3, 3, 2⟩

theorem valid002 : validSegment block002 := by
  intro q hlo hhi
  change 3 ≤ q at hlo
  change q ≤ 3 at hhi
  change alekseyevHit q 2
  exact hit002Part00 (by omega) (by omega)

end NewtonInterval
