import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit104Part00 {q : ℕ} (hlo : 178336877678380570912545 ≤ q) (hhi : q < 178336877678380570912546) :
    alekseyevHit q 82 := by
  have h : checkWindow 82 178336877678380570912545 178336877678380570912546 [
    ⟨178336877678380570912545, 178336877678380570912545, 82⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block104 : Segment := ⟨178336877678380570912545, 178336877678380570912545, 82⟩

theorem valid104 : validSegment block104 := by
  intro q hlo hhi
  change 178336877678380570912545 ≤ q at hlo
  change q ≤ 178336877678380570912545 at hhi
  change alekseyevHit q 82
  exact hit104Part00 (by omega) (by omega)

end NewtonInterval
