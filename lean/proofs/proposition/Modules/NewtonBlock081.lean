import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit081Part00 {q : ℕ} (hlo : 6701508294047630106 ≤ q) (hhi : q < 6701508294047630107) :
    alekseyevHit q 67 := by
  have h : checkWindow 67 6701508294047630106 6701508294047630107 [
    ⟨6701508294047630106, 6701508294047630106, 67⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block081 : Segment := ⟨6701508294047630106, 6701508294047630106, 67⟩

theorem valid081 : validSegment block081 := by
  intro q hlo hhi
  change 6701508294047630106 ≤ q at hlo
  change q ≤ 6701508294047630106 at hhi
  change alekseyevHit q 67
  exact hit081Part00 (by omega) (by omega)

end NewtonInterval
