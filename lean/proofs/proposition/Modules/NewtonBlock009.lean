import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit009Part00 {q : ℕ} (hlo : 100 ≤ q) (hhi : q < 177) :
    alekseyevHit q 9 := by
  have h : checkWindow 9 100 177 [
    ⟨100, 101, 9⟩,
    ⟨102, 108, 9⟩,
    ⟨109, 127, 9⟩,
    ⟨128, 155, 9⟩,
    ⟨156, 167, 9⟩,
    ⟨168, 173, 9⟩,
    ⟨174, 175, 9⟩,
    ⟨176, 176, 9⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block009 : Segment := ⟨100, 176, 9⟩

theorem valid009 : validSegment block009 := by
  intro q hlo hhi
  change 100 ≤ q at hlo
  change q ≤ 176 at hhi
  change alekseyevHit q 9
  exact hit009Part00 (by omega) (by omega)

end NewtonInterval
