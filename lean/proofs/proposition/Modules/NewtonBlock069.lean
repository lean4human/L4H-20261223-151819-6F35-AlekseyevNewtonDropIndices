import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit069Part00 {q : ℕ} (hlo : 226862248179812030 ≤ q) (hhi : q < 226862248179812040) :
    alekseyevHit q 63 := by
  have h : checkWindow 63 226862248179812030 226862248179812040 [
    ⟨226862248179812030, 226862248179812031, 63⟩,
    ⟨226862248179812032, 226862248179812037, 63⟩,
    ⟨226862248179812038, 226862248179812039, 63⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block069 : Segment := ⟨226862248179812030, 226862248179812039, 63⟩

theorem valid069 : validSegment block069 := by
  intro q hlo hhi
  change 226862248179812030 ≤ q at hlo
  change q ≤ 226862248179812039 at hhi
  change alekseyevHit q 63
  exact hit069Part00 (by omega) (by omega)

end NewtonInterval
