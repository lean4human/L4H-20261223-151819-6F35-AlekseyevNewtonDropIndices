import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit015Part00 {q : ℕ} (hlo : 1985 ≤ q) (hhi : q < 1986) :
    alekseyevHit q 13 := by
  have h : checkWindow 13 1985 1986 [
    ⟨1985, 1985, 13⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block015 : Segment := ⟨1985, 1985, 13⟩

theorem valid015 : validSegment block015 := by
  intro q hlo hhi
  change 1985 ≤ q at hlo
  change q ≤ 1985 at hhi
  change alekseyevHit q 13
  exact hit015Part00 (by omega) (by omega)

end NewtonInterval
