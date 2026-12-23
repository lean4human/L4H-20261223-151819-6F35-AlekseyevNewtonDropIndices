import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit037Part00 {q : ℕ} (hlo : 111705481 ≤ q) (hhi : q < 111707283) :
    alekseyevHit q 31 := by
  have h : checkWindow 31 111705481 111707283 [
    ⟨111705481, 111705482, 31⟩,
    ⟨111705483, 111705487, 31⟩,
    ⟨111705488, 111705493, 31⟩,
    ⟨111705494, 111705500, 31⟩,
    ⟨111705501, 111705515, 31⟩,
    ⟨111705516, 111705555, 31⟩,
    ⟨111705556, 111705641, 31⟩,
    ⟨111705642, 111705840, 31⟩,
    ⟨111705841, 111706279, 31⟩,
    ⟨111706280, 111706404, 31⟩,
    ⟨111706405, 111706676, 31⟩,
    ⟨111706677, 111707282, 31⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit037Part01 {q : ℕ} (hlo : 111707283 ≤ q) (hhi : q < 122808801) :
    alekseyevHit q 31 := by
  have h : checkWindow 31 111707283 122808801 [
    ⟨111707283, 111708635, 31⟩,
    ⟨111708636, 111711651, 31⟩,
    ⟨111711652, 111718386, 31⟩,
    ⟨111718387, 111732552, 31⟩,
    ⟨111732553, 111762440, 31⟩,
    ⟨111762441, 111825714, 31⟩,
    ⟨111825715, 111959267, 31⟩,
    ⟨111959268, 112241413, 31⟩,
    ⟨112241414, 112838850, 31⟩,
    ⟨112838851, 114110000, 31⟩,
    ⟨114110001, 116838318, 31⟩,
    ⟨116838319, 122808800, 31⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit037Part02 {q : ℕ} (hlo : 122808801 ≤ q) (hhi : q < 215972316) :
    alekseyevHit q 31 := by
  have h : checkWindow 31 122808801 215972316 [
    ⟨122808801, 136419373, 31⟩,
    ⟨136419374, 170252944, 31⟩,
    ⟨170252945, 192926134, 31⟩,
    ⟨192926135, 204721059, 31⟩,
    ⟨204721060, 210570166, 31⟩,
    ⟨210570167, 213405551, 31⟩,
    ⟨213405552, 214765367, 31⟩,
    ⟨214765368, 215414248, 31⟩,
    ⟨215414249, 215722904, 31⟩,
    ⟨215722905, 215869689, 31⟩,
    ⟨215869690, 215939392, 31⟩,
    ⟨215939393, 215972315, 31⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit037Part03 {q : ℕ} (hlo : 215972316 ≤ q) (hhi : q < 216002072) :
    alekseyevHit q 31 := by
  have h : checkWindow 31 215972316 216002072 [
    ⟨215972316, 215988171, 31⟩,
    ⟨215988172, 215995824, 31⟩,
    ⟨215995825, 215999265, 31⟩,
    ⟨215999266, 216000814, 31⟩,
    ⟨216000815, 216001505, 31⟩,
    ⟨216001506, 216001817, 31⟩,
    ⟨216001818, 216001956, 31⟩,
    ⟨216001957, 216002019, 31⟩,
    ⟨216002020, 216002051, 31⟩,
    ⟨216002052, 216002064, 31⟩,
    ⟨216002065, 216002069, 31⟩,
    ⟨216002070, 216002071, 31⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit037Part04 {q : ℕ} (hlo : 216002072 ≤ q) (hhi : q < 216002074) :
    alekseyevHit q 31 := by
  have h : checkWindow 31 216002072 216002074 [
    ⟨216002072, 216002072, 31⟩,
    ⟨216002073, 216002073, 31⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block037 : Segment := ⟨111705481, 216002073, 31⟩

theorem valid037 : validSegment block037 := by
  intro q hlo hhi
  change 111705481 ≤ q at hlo
  change q ≤ 216002073 at hhi
  change alekseyevHit q 31
  by_cases h00 : q < 111707283
  · exact hit037Part00 (by omega) h00
  by_cases h01 : q < 122808801
  · exact hit037Part01 (by omega) h01
  by_cases h02 : q < 215972316
  · exact hit037Part02 (by omega) h02
  by_cases h03 : q < 216002072
  · exact hit037Part03 (by omega) h03
  exact hit037Part04 (by omega) (by omega)

end NewtonInterval
