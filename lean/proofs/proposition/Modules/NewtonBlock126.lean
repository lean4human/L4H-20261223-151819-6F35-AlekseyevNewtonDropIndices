import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit126Part00 {q : ℕ} (hlo : 9730468973526866305515404628 ≤ q) (hhi : q < 9730468973526866305515404629) :
    alekseyevHit q 98 := by
  have h : checkWindow 98 9730468973526866305515404628 9730468973526866305515404629 [
    ⟨9730468973526866305515404628, 9730468973526866305515404628, 98⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block126 : Segment := ⟨9730468973526866305515404628, 9730468973526866305515404628, 98⟩

theorem valid126 : validSegment block126 := by
  intro q hlo hhi
  change 9730468973526866305515404628 ≤ q at hlo
  change q ≤ 9730468973526866305515404628 at hhi
  change alekseyevHit q 98
  exact hit126Part00 (by omega) (by omega)

end NewtonInterval
