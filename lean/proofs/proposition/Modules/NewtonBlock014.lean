import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit014Part00 {q : ℕ} (hlo : 1980 ≤ q) (hhi : q < 1985) :
    alekseyevHit q 14 := by
  have h : checkWindow 14 1980 1985 [
    ⟨1980, 1980, 14⟩,
    ⟨1981, 1984, 14⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block014 : Segment := ⟨1980, 1984, 14⟩

theorem valid014 : validSegment block014 := by
  intro q hlo hhi
  change 1980 ≤ q at hlo
  change q ≤ 1984 at hhi
  change alekseyevHit q 14
  exact hit014Part00 (by omega) (by omega)

end NewtonInterval
