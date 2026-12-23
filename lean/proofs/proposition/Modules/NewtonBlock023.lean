import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit023Part00 {q : ℕ} (hlo : 45908 ≤ q) (hhi : q < 71985) :
    alekseyevHit q 19 := by
  have h : checkWindow 19 45908 71985 [
    ⟨45908, 45908, 19⟩,
    ⟨45909, 45912, 19⟩,
    ⟨45913, 45920, 19⟩,
    ⟨45921, 45940, 19⟩,
    ⟨45941, 45987, 19⟩,
    ⟨45988, 46103, 19⟩,
    ⟨46104, 46353, 19⟩,
    ⟨46354, 46900, 19⟩,
    ⟨46901, 48120, 19⟩,
    ⟨48121, 50899, 19⟩,
    ⟨50900, 57565, 19⟩,
    ⟨57566, 71984, 19⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit023Part01 {q : ℕ} (hlo : 71985 ≤ q) (hhi : q < 86910) :
    alekseyevHit q 19 := by
  have h : checkWindow 19 71985 86910 [
    ⟨71985, 79730, 19⟩,
    ⟨79731, 83552, 19⟩,
    ⟨83553, 85357, 19⟩,
    ⟨85358, 86207, 19⟩,
    ⟨86208, 86599, 19⟩,
    ⟨86600, 86779, 19⟩,
    ⟨86780, 86855, 19⟩,
    ⟨86856, 86887, 19⟩,
    ⟨86888, 86901, 19⟩,
    ⟨86902, 86906, 19⟩,
    ⟨86907, 86907, 19⟩,
    ⟨86908, 86909, 19⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit023Part02 {q : ℕ} (hlo : 86910 ≤ q) (hhi : q < 86912) :
    alekseyevHit q 19 := by
  have h : checkWindow 19 86910 86912 [
    ⟨86910, 86910, 19⟩,
    ⟨86911, 86911, 19⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block023 : Segment := ⟨45908, 86911, 19⟩

theorem valid023 : validSegment block023 := by
  intro q hlo hhi
  change 45908 ≤ q at hlo
  change q ≤ 86911 at hhi
  change alekseyevHit q 19
  by_cases h00 : q < 71985
  · exact hit023Part00 (by omega) h00
  by_cases h01 : q < 86910
  · exact hit023Part01 (by omega) h01
  exact hit023Part02 (by omega) (by omega)

end NewtonInterval
