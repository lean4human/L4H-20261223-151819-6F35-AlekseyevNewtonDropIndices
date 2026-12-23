import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit032Part00 {q : ℕ} (hlo : 15558747 ≤ q) (hhi : q < 15583382) :
    alekseyevHit q 28 := by
  have h : checkWindow 28 15558747 15583382 [
    ⟨15558747, 15558748, 28⟩,
    ⟨15558749, 15558752, 28⟩,
    ⟨15558753, 15558762, 28⟩,
    ⟨15558763, 15558788, 28⟩,
    ⟨15558789, 15558844, 28⟩,
    ⟨15558845, 15558968, 28⟩,
    ⟨15558969, 15559245, 28⟩,
    ⟨15559246, 15559875, 28⟩,
    ⟨15559876, 15561303, 28⟩,
    ⟨15561304, 15564165, 28⟩,
    ⟨15564166, 15570277, 28⟩,
    ⟨15570278, 15583381, 28⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit032Part01 {q : ℕ} (hlo : 15583382 ≤ q) (hhi : q < 29734845) :
    alekseyevHit q 28 := by
  have h : checkWindow 28 15583382 29734845 [
    ⟨15583382, 15611229, 28⟩,
    ⟨15611230, 15670373, 28⟩,
    ⟨15670374, 15796868, 28⟩,
    ⟨15796869, 16068780, 28⟩,
    ⟨16068781, 16661511, 28⟩,
    ⟨16661512, 17992963, 28⟩,
    ⟨17992964, 21180129, 28⟩,
    ⟨21180130, 25445894, 28⟩,
    ⟨25445895, 27746216, 28⟩,
    ⟨27746217, 28902937, 28⟩,
    ⟨28902938, 29465597, 28⟩,
    ⟨29465598, 29734844, 28⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit032Part02 {q : ℕ} (hlo : 29734845 ≤ q) (hhi : q < 29977876) :
    alekseyevHit q 28 := by
  have h : checkWindow 28 29734845 29977876 [
    ⟨29734845, 29862800, 28⟩,
    ⟨29862801, 29923486, 28⟩,
    ⟨29923487, 29952211, 28⟩,
    ⟨29952212, 29965629, 28⟩,
    ⟨29965630, 29972020, 28⟩,
    ⟨29972021, 29975077, 28⟩,
    ⟨29975078, 29976432, 28⟩,
    ⟨29976433, 29977037, 28⟩,
    ⟨29977038, 29977522, 28⟩,
    ⟨29977523, 29977735, 28⟩,
    ⟨29977736, 29977832, 28⟩,
    ⟨29977833, 29977875, 28⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit032Part03 {q : ℕ} (hlo : 29977876 ≤ q) (hhi : q < 29977903) :
    alekseyevHit q 28 := by
  have h : checkWindow 28 29977876 29977903 [
    ⟨29977876, 29977892, 28⟩,
    ⟨29977893, 29977899, 28⟩,
    ⟨29977900, 29977901, 28⟩,
    ⟨29977902, 29977902, 28⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block032 : Segment := ⟨15558747, 29977902, 28⟩

theorem valid032 : validSegment block032 := by
  intro q hlo hhi
  change 15558747 ≤ q at hlo
  change q ≤ 29977902 at hhi
  change alekseyevHit q 28
  by_cases h00 : q < 15583382
  · exact hit032Part00 (by omega) h00
  by_cases h01 : q < 29734845
  · exact hit032Part01 (by omega) h01
  by_cases h02 : q < 29977876
  · exact hit032Part02 (by omega) h02
  exact hit032Part03 (by omega) (by omega)

end NewtonInterval
