import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit007Part00 {q : ℕ} (hlo : 33 ≤ q) (hhi : q < 56) :
    alekseyevHit q 7 := by
  have h : checkWindow 7 33 56 [
    ⟨33, 34, 7⟩,
    ⟨35, 40, 7⟩,
    ⟨41, 49, 7⟩,
    ⟨50, 53, 7⟩,
    ⟨54, 54, 7⟩,
    ⟨55, 55, 7⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block007 : Segment := ⟨33, 55, 7⟩

theorem valid007 : validSegment block007 := by
  intro q hlo hhi
  change 33 ≤ q at hlo
  change q ≤ 55 at hhi
  change alekseyevHit q 7
  exact hit007Part00 (by omega) (by omega)

end NewtonInterval
