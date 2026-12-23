import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit125Part00 {q : ℕ} (hlo : 9730468973526866305515404624 ≤ q) (hhi : q < 9730468973526866305515404628) :
    alekseyevHit q 99 := by
  have h : checkWindow 99 9730468973526866305515404624 9730468973526866305515404628 [
    ⟨9730468973526866305515404624, 9730468973526866305515404626, 99⟩,
    ⟨9730468973526866305515404627, 9730468973526866305515404627, 99⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block125 : Segment := ⟨9730468973526866305515404624, 9730468973526866305515404627, 99⟩

theorem valid125 : validSegment block125 := by
  intro q hlo hhi
  change 9730468973526866305515404624 ≤ q at hlo
  change q ≤ 9730468973526866305515404627 at hhi
  change alekseyevHit q 99
  exact hit125Part00 (by omega) (by omega)

end NewtonInterval
