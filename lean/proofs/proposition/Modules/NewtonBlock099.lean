import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit099Part00 {q : ℕ} (hlo : 90301588682150969903662 ≤ q) (hhi : q < 90301588682150969903682) :
    alekseyevHit q 81 := by
  have h : checkWindow 81 90301588682150969903662 90301588682150969903682 [
    ⟨90301588682150969903662, 90301588682150969903672, 81⟩,
    ⟨90301588682150969903673, 90301588682150969903678, 81⟩,
    ⟨90301588682150969903679, 90301588682150969903680, 81⟩,
    ⟨90301588682150969903681, 90301588682150969903681, 81⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block099 : Segment := ⟨90301588682150969903662, 90301588682150969903681, 81⟩

theorem valid099 : validSegment block099 := by
  intro q hlo hhi
  change 90301588682150969903662 ≤ q at hlo
  change q ≤ 90301588682150969903681 at hhi
  change alekseyevHit q 81
  exact hit099Part00 (by omega) (by omega)

end NewtonInterval
