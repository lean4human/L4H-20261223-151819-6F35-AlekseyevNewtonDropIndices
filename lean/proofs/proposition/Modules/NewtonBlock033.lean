import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit033Part00 {q : ℕ} (hlo : 29977903 ≤ q) (hhi : q < 29977904) :
    alekseyevHit q 29 := by
  have h : checkWindow 29 29977903 29977904 [
    ⟨29977903, 29977903, 29⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block033 : Segment := ⟨29977903, 29977903, 29⟩

theorem valid033 : validSegment block033 := by
  intro q hlo hhi
  change 29977903 ≤ q at hlo
  change q ≤ 29977903 at hhi
  change alekseyevHit q 29
  exact hit033Part00 (by omega) (by omega)

end NewtonInterval
