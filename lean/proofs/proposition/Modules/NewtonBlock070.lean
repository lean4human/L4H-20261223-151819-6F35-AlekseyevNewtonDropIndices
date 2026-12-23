import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit070Part00 {q : ℕ} (hlo : 226862248179812040 ≤ q) (hhi : q < 226862248179812042) :
    alekseyevHit q 62 := by
  have h : checkWindow 62 226862248179812040 226862248179812042 [
    ⟨226862248179812040, 226862248179812040, 62⟩,
    ⟨226862248179812041, 226862248179812041, 62⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block070 : Segment := ⟨226862248179812040, 226862248179812041, 62⟩

theorem valid070 : validSegment block070 := by
  intro q hlo hhi
  change 226862248179812040 ≤ q at hlo
  change q ≤ 226862248179812041 at hhi
  change alekseyevHit q 62
  exact hit070Part00 (by omega) (by omega)

end NewtonInterval
