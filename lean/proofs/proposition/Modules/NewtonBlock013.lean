import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit013Part00 {q : ℕ} (hlo : 1073 ≤ q) (hhi : q < 1975) :
    alekseyevHit q 13 := by
  have h : checkWindow 13 1073 1975 [
    ⟨1073, 1073, 13⟩,
    ⟨1074, 1076, 13⟩,
    ⟨1077, 1083, 13⟩,
    ⟨1084, 1103, 13⟩,
    ⟨1104, 1150, 13⟩,
    ⟨1151, 1262, 13⟩,
    ⟨1263, 1566, 13⟩,
    ⟨1567, 1786, 13⟩,
    ⟨1787, 1892, 13⟩,
    ⟨1893, 1942, 13⟩,
    ⟨1943, 1965, 13⟩,
    ⟨1966, 1974, 13⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit013Part01 {q : ℕ} (hlo : 1975 ≤ q) (hhi : q < 1980) :
    alekseyevHit q 13 := by
  have h : checkWindow 13 1975 1980 [
    ⟨1975, 1977, 13⟩,
    ⟨1978, 1979, 13⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block013 : Segment := ⟨1073, 1979, 13⟩

theorem valid013 : validSegment block013 := by
  intro q hlo hhi
  change 1073 ≤ q at hlo
  change q ≤ 1979 at hhi
  change alekseyevHit q 13
  by_cases h00 : q < 1975
  · exact hit013Part00 (by omega) h00
  exact hit013Part01 (by omega) (by omega)

end NewtonInterval
