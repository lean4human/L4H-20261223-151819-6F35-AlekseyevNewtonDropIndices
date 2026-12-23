import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit011Part00 {q : ℕ} (hlo : 321 ≤ q) (hhi : q < 585) :
    alekseyevHit q 11 := by
  have h : checkWindow 11 321 585 [
    ⟨321, 323, 11⟩,
    ⟨324, 330, 11⟩,
    ⟨331, 346, 11⟩,
    ⟨347, 390, 11⟩,
    ⟨391, 491, 11⟩,
    ⟨492, 542, 11⟩,
    ⟨543, 564, 11⟩,
    ⟨565, 574, 11⟩,
    ⟨575, 578, 11⟩,
    ⟨579, 582, 11⟩,
    ⟨583, 584, 11⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block011 : Segment := ⟨321, 584, 11⟩

theorem valid011 : validSegment block011 := by
  intro q hlo hhi
  change 321 ≤ q at hlo
  change q ≤ 584 at hhi
  change alekseyevHit q 11
  exact hit011Part00 (by omega) (by omega)

end NewtonInterval
