import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit000Part00 {q : ℕ} (hlo : 1 ≤ q) (hhi : q < 2) :
    alekseyevHit q 0 := by
  have h : checkWindow 0 1 2 [
    ⟨1, 1, 0⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block000 : Segment := ⟨1, 1, 0⟩

theorem valid000 : validSegment block000 := by
  intro q hlo hhi
  change 1 ≤ q at hlo
  change q ≤ 1 at hhi
  change alekseyevHit q 0
  exact hit000Part00 (by omega) (by omega)

end NewtonInterval
