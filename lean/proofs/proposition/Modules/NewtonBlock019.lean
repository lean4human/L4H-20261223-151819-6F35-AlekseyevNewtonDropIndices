import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit019Part00 {q : ℕ} (hlo : 12909 ≤ q) (hhi : q < 22234) :
    alekseyevHit q 17 := by
  have h : checkWindow 17 12909 22234 [
    ⟨12909, 12909, 17⟩,
    ⟨12910, 12912, 17⟩,
    ⟨12913, 12918, 17⟩,
    ⟨12919, 12934, 17⟩,
    ⟨12935, 12960, 17⟩,
    ⟨12961, 13020, 17⟩,
    ⟨13021, 13150, 17⟩,
    ⟨13151, 13447, 17⟩,
    ⟨13448, 14124, 17⟩,
    ⟨14125, 15758, 17⟩,
    ⟨15759, 19976, 17⟩,
    ⟨19977, 22233, 17⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit019Part01 {q : ℕ} (hlo : 22234 ≤ q) (hhi : q < 24305) :
    alekseyevHit q 17 := by
  have h : checkWindow 17 22234 24305 [
    ⟨22234, 23338, 17⟩,
    ⟨23339, 23866, 17⟩,
    ⟨23867, 24105, 17⟩,
    ⟨24106, 24212, 17⟩,
    ⟨24213, 24267, 17⟩,
    ⟨24268, 24290, 17⟩,
    ⟨24291, 24298, 17⟩,
    ⟨24299, 24302, 17⟩,
    ⟨24303, 24303, 17⟩,
    ⟨24304, 24304, 17⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block019 : Segment := ⟨12909, 24304, 17⟩

theorem valid019 : validSegment block019 := by
  intro q hlo hhi
  change 12909 ≤ q at hlo
  change q ≤ 24304 at hhi
  change alekseyevHit q 17
  by_cases h00 : q < 22234
  · exact hit019Part00 (by omega) h00
  exact hit019Part01 (by omega) (by omega)

end NewtonInterval
