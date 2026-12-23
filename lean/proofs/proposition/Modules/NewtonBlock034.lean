import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit034Part00 {q : ℕ} (hlo : 29977904 ≤ q) (hhi : q < 29977910) :
    alekseyevHit q 28 := by
  have h : checkWindow 28 29977904 29977910 [
    ⟨29977904, 29977908, 28⟩,
    ⟨29977909, 29977909, 28⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block034 : Segment := ⟨29977904, 29977909, 28⟩

theorem valid034 : validSegment block034 := by
  intro q hlo hhi
  change 29977904 ≤ q at hlo
  change q ≤ 29977909 at hhi
  change alekseyevHit q 28
  exact hit034Part00 (by omega) (by omega)

end NewtonInterval
