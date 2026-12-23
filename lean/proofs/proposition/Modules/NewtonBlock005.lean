import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit005Part00 {q : ℕ} (hlo : 11 ≤ q) (hhi : q < 19) :
    alekseyevHit q 5 := by
  have h : checkWindow 5 11 19 [
    ⟨11, 11, 5⟩,
    ⟨12, 14, 5⟩,
    ⟨15, 17, 5⟩,
    ⟨18, 18, 5⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block005 : Segment := ⟨11, 18, 5⟩

theorem valid005 : validSegment block005 := by
  intro q hlo hhi
  change 11 ≤ q at hlo
  change q ≤ 18 at hhi
  change alekseyevHit q 5
  exact hit005Part00 (by omega) (by omega)

end NewtonInterval
