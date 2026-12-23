import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit103Part00 {q : ℕ} (hlo : 178336877678380570912543 ≤ q) (hhi : q < 178336877678380570912545) :
    alekseyevHit q 83 := by
  have h : checkWindow 83 178336877678380570912543 178336877678380570912545 [
    ⟨178336877678380570912543, 178336877678380570912543, 83⟩,
    ⟨178336877678380570912544, 178336877678380570912544, 83⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block103 : Segment := ⟨178336877678380570912543, 178336877678380570912544, 83⟩

theorem valid103 : validSegment block103 := by
  intro q hlo hhi
  change 178336877678380570912543 ≤ q at hlo
  change q ≤ 178336877678380570912544 at hhi
  change alekseyevHit q 83
  exact hit103Part00 (by omega) (by omega)

end NewtonInterval
