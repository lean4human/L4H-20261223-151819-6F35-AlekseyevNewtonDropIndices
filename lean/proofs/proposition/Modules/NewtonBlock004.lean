import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit004Part00 {q : ℕ} (hlo : 7 ≤ q) (hhi : q < 11) :
    alekseyevHit q 4 := by
  have h : checkWindow 4 7 11 [
    ⟨7, 7, 4⟩,
    ⟨8, 10, 4⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block004 : Segment := ⟨7, 10, 4⟩

theorem valid004 : validSegment block004 := by
  intro q hlo hhi
  change 7 ≤ q at hlo
  change q ≤ 10 at hhi
  change alekseyevHit q 4
  exact hit004Part00 (by omega) (by omega)

end NewtonInterval
