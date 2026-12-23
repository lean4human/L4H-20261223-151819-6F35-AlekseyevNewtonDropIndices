import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit021Part00 {q : ℕ} (hlo : 45886 ≤ q) (hhi : q < 45905) :
    alekseyevHit q 19 := by
  have h : checkWindow 19 45886 45905 [
    ⟨45886, 45888, 19⟩,
    ⟨45889, 45892, 19⟩,
    ⟨45893, 45904, 19⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block021 : Segment := ⟨45886, 45904, 19⟩

theorem valid021 : validSegment block021 := by
  intro q hlo hhi
  change 45886 ≤ q at hlo
  change q ≤ 45904 at hhi
  change alekseyevHit q 19
  exact hit021Part00 (by omega) (by omega)

end NewtonInterval
