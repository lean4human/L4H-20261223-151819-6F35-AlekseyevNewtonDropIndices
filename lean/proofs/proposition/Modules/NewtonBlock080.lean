import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit080Part00 {q : ℕ} (hlo : 6701508294047630105 ≤ q) (hhi : q < 6701508294047630106) :
    alekseyevHit q 68 := by
  have h : checkWindow 68 6701508294047630105 6701508294047630106 [
    ⟨6701508294047630105, 6701508294047630105, 68⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block080 : Segment := ⟨6701508294047630105, 6701508294047630105, 68⟩

theorem valid080 : validSegment block080 := by
  intro q hlo hhi
  change 6701508294047630105 ≤ q at hlo
  change q ≤ 6701508294047630105 at hhi
  change alekseyevHit q 68
  exact hit080Part00 (by omega) (by omega)

end NewtonInterval
