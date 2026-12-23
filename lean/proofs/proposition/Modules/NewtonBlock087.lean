import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit087Part00 {q : ℕ} (hlo : 101002758808388906870 ≤ q) (hhi : q < 101002758808388906872) :
    alekseyevHit q 71 := by
  have h : checkWindow 71 101002758808388906870 101002758808388906872 [
    ⟨101002758808388906870, 101002758808388906870, 71⟩,
    ⟨101002758808388906871, 101002758808388906871, 71⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block087 : Segment := ⟨101002758808388906870, 101002758808388906871, 71⟩

theorem valid087 : validSegment block087 := by
  intro q hlo hhi
  change 101002758808388906870 ≤ q at hlo
  change q ≤ 101002758808388906871 at hhi
  change alekseyevHit q 71
  exact hit087Part00 (by omega) (by omega)

end NewtonInterval
