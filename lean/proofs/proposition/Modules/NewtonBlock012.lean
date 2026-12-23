import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit012Part00 {q : ℕ} (hlo : 585 ≤ q) (hhi : q < 1072) :
    alekseyevHit q 12 := by
  have h : checkWindow 12 585 1072 [
    ⟨585, 585, 12⟩,
    ⟨586, 588, 12⟩,
    ⟨589, 597, 12⟩,
    ⟨598, 617, 12⟩,
    ⟨618, 668, 12⟩,
    ⟨669, 800, 12⟩,
    ⟨801, 946, 12⟩,
    ⟨947, 1016, 12⟩,
    ⟨1017, 1048, 12⟩,
    ⟨1049, 1061, 12⟩,
    ⟨1062, 1068, 12⟩,
    ⟨1069, 1071, 12⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit012Part01 {q : ℕ} (hlo : 1072 ≤ q) (hhi : q < 1073) :
    alekseyevHit q 12 := by
  have h : checkWindow 12 1072 1073 [
    ⟨1072, 1072, 12⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block012 : Segment := ⟨585, 1072, 12⟩

theorem valid012 : validSegment block012 := by
  intro q hlo hhi
  change 585 ≤ q at hlo
  change q ≤ 1072 at hhi
  change alekseyevHit q 12
  by_cases h00 : q < 1072
  · exact hit012Part00 (by omega) h00
  exact hit012Part01 (by omega) (by omega)

end NewtonInterval
