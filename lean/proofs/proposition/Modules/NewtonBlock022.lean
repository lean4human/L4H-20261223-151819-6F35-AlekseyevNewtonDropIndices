import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit022Part00 {q : ℕ} (hlo : 45905 ≤ q) (hhi : q < 45908) :
    alekseyevHit q 18 := by
  have h : checkWindow 18 45905 45908 [
    ⟨45905, 45906, 18⟩,
    ⟨45907, 45907, 18⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block022 : Segment := ⟨45905, 45907, 18⟩

theorem valid022 : validSegment block022 := by
  intro q hlo hhi
  change 45905 ≤ q at hlo
  change q ≤ 45907 at hhi
  change alekseyevHit q 18
  exact hit022Part00 (by omega) (by omega)

end NewtonInterval
