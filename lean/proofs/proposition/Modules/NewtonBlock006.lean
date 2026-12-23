import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit006Part00 {q : ℕ} (hlo : 19 ≤ q) (hhi : q < 33) :
    alekseyevHit q 6 := by
  have h : checkWindow 6 19 33 [
    ⟨19, 19, 6⟩,
    ⟨20, 23, 6⟩,
    ⟨24, 28, 6⟩,
    ⟨29, 30, 6⟩,
    ⟨31, 31, 6⟩,
    ⟨32, 32, 6⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block006 : Segment := ⟨19, 32, 6⟩

theorem valid006 : validSegment block006 := by
  intro q hlo hhi
  change 19 ≤ q at hlo
  change q ≤ 32 at hhi
  change alekseyevHit q 6
  exact hit006Part00 (by omega) (by omega)

end NewtonInterval
