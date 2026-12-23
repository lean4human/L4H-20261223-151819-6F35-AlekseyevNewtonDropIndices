import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit040Part00 {q : ℕ} (hlo : 810146986 ≤ q) (hhi : q < 810161690) :
    alekseyevHit q 34 := by
  have h : checkWindow 34 810146986 810161690 [
    ⟨810146986, 810146986, 34⟩,
    ⟨810146987, 810146990, 34⟩,
    ⟨810146991, 810146998, 34⟩,
    ⟨810146999, 810147019, 34⟩,
    ⟨810147020, 810147069, 34⟩,
    ⟨810147070, 810147170, 34⟩,
    ⟨810147171, 810147396, 34⟩,
    ⟨810147397, 810147886, 34⟩,
    ⟨810147887, 810148975, 34⟩,
    ⟨810148976, 810151378, 34⟩,
    ⟨810151379, 810154596, 34⟩,
    ⟨810154597, 810161689, 34⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit040Part01 {q : ℕ} (hlo : 810161690 ≤ q) (hhi : q < 919545879) :
    alekseyevHit q 34 := by
  have h : checkWindow 34 810161690 919545879 [
    ⟨810161690, 810177353, 34⟩,
    ⟨810177354, 810209857, 34⟩,
    ⟨810209858, 810277440, 34⟩,
    ⟨810277441, 810420419, 34⟩,
    ⟨810420420, 810719471, 34⟩,
    ⟨810719472, 811348781, 34⟩,
    ⟨811348782, 812670898, 34⟩,
    ⟨812670899, 815452863, 34⟩,
    ⟨815452864, 821323229, 34⟩,
    ⟨821323230, 833782745, 34⟩,
    ⟨833782746, 860548879, 34⟩,
    ⟨860548880, 919545878, 34⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit040Part02 {q : ℕ} (hlo : 919545879 ≤ q) (hhi : q < 1571034421) :
    alekseyevHit q 34 := by
  have h : checkWindow 34 919545879 1571034421 [
    ⟨919545879, 1056799058, 34⟩,
    ⟨1056799059, 1300434253, 34⟩,
    ⟨1300434254, 1435649761, 34⟩,
    ⟨1435649762, 1505012339, 34⟩,
    ⟨1505012340, 1539273564, 34⟩,
    ⟨1539273565, 1555893469, 34⟩,
    ⟨1555893470, 1563886612, 34⟩,
    ⟨1563886613, 1567714682, 34⟩,
    ⟨1567714683, 1569543961, 34⟩,
    ⟨1569543962, 1570417957, 34⟩,
    ⟨1570417958, 1570835659, 34⟩,
    ⟨1570835660, 1571034420, 34⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit040Part03 {q : ℕ} (hlo : 1571034421 ≤ q) (hhi : q < 1571216311) :
    alekseyevHit q 34 := by
  have h : checkWindow 34 1571034421 1571216311 [
    ⟨1571034421, 1571129845, 34⟩,
    ⟨1571129846, 1571174473, 34⟩,
    ⟨1571174474, 1571196030, 34⟩,
    ⟨1571196031, 1571207111, 34⟩,
    ⟨1571207112, 1571212136, 34⟩,
    ⟨1571212137, 1571214426, 34⟩,
    ⟨1571214427, 1571215460, 34⟩,
    ⟨1571215461, 1571215936, 34⟩,
    ⟨1571215937, 1571216153, 34⟩,
    ⟨1571216154, 1571216253, 34⟩,
    ⟨1571216254, 1571216293, 34⟩,
    ⟨1571216294, 1571216310, 34⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit040Part04 {q : ℕ} (hlo : 1571216311 ≤ q) (hhi : q < 1571216322) :
    alekseyevHit q 34 := by
  have h : checkWindow 34 1571216311 1571216322 [
    ⟨1571216311, 1571216316, 34⟩,
    ⟨1571216317, 1571216318, 34⟩,
    ⟨1571216319, 1571216319, 34⟩,
    ⟨1571216320, 1571216320, 34⟩,
    ⟨1571216321, 1571216321, 34⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block040 : Segment := ⟨810146986, 1571216321, 34⟩

theorem valid040 : validSegment block040 := by
  intro q hlo hhi
  change 810146986 ≤ q at hlo
  change q ≤ 1571216321 at hhi
  change alekseyevHit q 34
  by_cases h00 : q < 810161690
  · exact hit040Part00 (by omega) h00
  by_cases h01 : q < 919545879
  · exact hit040Part01 (by omega) h01
  by_cases h02 : q < 1571034421
  · exact hit040Part02 (by omega) h02
  by_cases h03 : q < 1571216311
  · exact hit040Part03 (by omega) h03
  exact hit040Part04 (by omega) (by omega)

end NewtonInterval
