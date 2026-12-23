import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit008Part00 {q : ℕ} (hlo : 56 ≤ q) (hhi : q < 100) :
    alekseyevHit q 8 := by
  have h : checkWindow 8 56 100 [
    ⟨56, 57, 8⟩,
    ⟨58, 61, 8⟩,
    ⟨62, 71, 8⟩,
    ⟨72, 87, 8⟩,
    ⟨88, 94, 8⟩,
    ⟨95, 96, 8⟩,
    ⟨97, 97, 8⟩,
    ⟨98, 99, 8⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block008 : Segment := ⟨56, 99, 8⟩

theorem valid008 : validSegment block008 := by
  intro q hlo hhi
  change 56 ≤ q at hlo
  change q ≤ 99 at hhi
  change alekseyevHit q 8
  exact hit008Part00 (by omega) (by omega)

end NewtonInterval
