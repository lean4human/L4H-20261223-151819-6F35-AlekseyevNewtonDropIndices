import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit086Part00 {q : ℕ} (hlo : 101002758808388906869 ≤ q) (hhi : q < 101002758808388906870) :
    alekseyevHit q 72 := by
  have h : checkWindow 72 101002758808388906869 101002758808388906870 [
    ⟨101002758808388906869, 101002758808388906869, 72⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block086 : Segment := ⟨101002758808388906869, 101002758808388906869, 72⟩

theorem valid086 : validSegment block086 := by
  intro q hlo hhi
  change 101002758808388906869 ≤ q at hlo
  change q ≤ 101002758808388906869 at hhi
  change alekseyevHit q 72
  exact hit086Part00 (by omega) (by omega)

end NewtonInterval
