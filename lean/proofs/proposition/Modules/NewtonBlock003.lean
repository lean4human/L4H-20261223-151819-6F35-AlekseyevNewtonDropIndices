import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit003Part00 {q : ℕ} (hlo : 4 ≤ q) (hhi : q < 7) :
    alekseyevHit q 3 := by
  have h : checkWindow 3 4 7 [
    ⟨4, 4, 3⟩,
    ⟨5, 6, 3⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block003 : Segment := ⟨4, 6, 3⟩

theorem valid003 : validSegment block003 := by
  intro q hlo hhi
  change 4 ≤ q at hlo
  change q ≤ 6 at hhi
  change alekseyevHit q 3
  exact hit003Part00 (by omega) (by omega)

end NewtonInterval
