import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit020Part00 {q : ℕ} (hlo : 24305 ≤ q) (hhi : q < 42367) :
    alekseyevHit q 18 := by
  have h : checkWindow 18 24305 42367 [
    ⟨24305, 24306, 18⟩,
    ⟨24307, 24312, 18⟩,
    ⟨24313, 24326, 18⟩,
    ⟨24327, 24358, 18⟩,
    ⟨24359, 24420, 18⟩,
    ⟨24421, 24567, 18⟩,
    ⟨24568, 24881, 18⟩,
    ⟨24882, 25590, 18⟩,
    ⟨25591, 27227, 18⟩,
    ⟨27228, 31223, 18⟩,
    ⟨31224, 38507, 18⟩,
    ⟨38508, 42366, 18⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit020Part01 {q : ℕ} (hlo : 42367 ≤ q) (hhi : q < 45886) :
    alekseyevHit q 18 := by
  have h : checkWindow 18 42367 45886 [
    ⟨42367, 44257, 18⟩,
    ⟨44258, 45141, 18⟩,
    ⟨45142, 45551, 18⟩,
    ⟨45552, 45734, 18⟩,
    ⟨45735, 45822, 18⟩,
    ⟨45823, 45860, 18⟩,
    ⟨45861, 45875, 18⟩,
    ⟨45876, 45881, 18⟩,
    ⟨45882, 45883, 18⟩,
    ⟨45884, 45884, 18⟩,
    ⟨45885, 45885, 18⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block020 : Segment := ⟨24305, 45885, 18⟩

theorem valid020 : validSegment block020 := by
  intro q hlo hhi
  change 24305 ≤ q at hlo
  change q ≤ 45885 at hhi
  change alekseyevHit q 18
  by_cases h00 : q < 42367
  · exact hit020Part00 (by omega) h00
  exact hit020Part01 (by omega) (by omega)

end NewtonInterval
