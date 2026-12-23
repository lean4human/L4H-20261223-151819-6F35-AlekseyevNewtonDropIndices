import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit026Part00 {q : ℕ} (hlo : 314181 ≤ q) (hhi : q < 337378) :
    alekseyevHit q 22 := by
  have h : checkWindow 22 314181 337378 [
    ⟨314181, 314182, 22⟩,
    ⟨314183, 314187, 22⟩,
    ⟨314188, 314196, 22⟩,
    ⟨314197, 314220, 22⟩,
    ⟨314221, 314276, 22⟩,
    ⟨314277, 314408, 22⟩,
    ⟨314409, 314647, 22⟩,
    ⟨314648, 315210, 22⟩,
    ⟨315211, 316400, 22⟩,
    ⟨316401, 319004, 22⟩,
    ⟨319005, 324713, 22⟩,
    ⟨324714, 337377, 22⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit026Part01 {q : ℕ} (hlo : 337378 ≤ q) (hhi : q < 599276) :
    alekseyevHit q 22 := by
  have h : checkWindow 22 337378 599276 [
    ⟨337378, 366423, 22⟩,
    ⟨366424, 438015, 22⟩,
    ⟨438016, 518202, 22⟩,
    ⟨518203, 560248, 22⟩,
    ⟨560249, 580878, 22⟩,
    ⟨580879, 590697, 22⟩,
    ⟨590698, 595310, 22⟩,
    ⟨595311, 597492, 22⟩,
    ⟨597493, 598508, 22⟩,
    ⟨598509, 598985, 22⟩,
    ⟨598986, 599188, 22⟩,
    ⟨599189, 599275, 22⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit026Part02 {q : ℕ} (hlo : 599276 ≤ q) (hhi : q < 599343) :
    alekseyevHit q 22 := by
  have h : checkWindow 22 599276 599343 [
    ⟨599276, 599313, 22⟩,
    ⟨599314, 599329, 22⟩,
    ⟨599330, 599335, 22⟩,
    ⟨599336, 599340, 22⟩,
    ⟨599341, 599341, 22⟩,
    ⟨599342, 599342, 22⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block026 : Segment := ⟨314181, 599342, 22⟩

theorem valid026 : validSegment block026 := by
  intro q hlo hhi
  change 314181 ≤ q at hlo
  change q ≤ 599342 at hhi
  change alekseyevHit q 22
  by_cases h00 : q < 337378
  · exact hit026Part00 (by omega) h00
  by_cases h01 : q < 599276
  · exact hit026Part01 (by omega) h01
  exact hit026Part02 (by omega) (by omega)

end NewtonInterval
