import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit028Part00 {q : ℕ} (hlo : 1145657 ≤ q) (hhi : q < 1187483) :
    alekseyevHit q 24 := by
  have h : checkWindow 24 1145657 1187483 [
    ⟨1145657, 1145660, 24⟩,
    ⟨1145661, 1145670, 24⟩,
    ⟨1145671, 1145691, 24⟩,
    ⟨1145692, 1145740, 24⟩,
    ⟨1145741, 1145854, 24⟩,
    ⟨1145855, 1146097, 24⟩,
    ⟨1146098, 1146559, 24⟩,
    ⟨1146560, 1147612, 24⟩,
    ⟨1147613, 1149833, 24⟩,
    ⟨1149834, 1154634, 24⟩,
    ⟨1154635, 1164987, 24⟩,
    ⟨1164988, 1187482, 24⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit028Part01 {q : ℕ} (hlo : 1187483 ≤ q) (hhi : q < 2193328) :
    alekseyevHit q 24 := by
  have h : checkWindow 24 1187483 2193328 [
    ⟨1187483, 1237229, 24⟩,
    ⟨1237230, 1351205, 24⟩,
    ⟨1351206, 1632161, 24⟩,
    ⟨1632162, 1910894, 24⟩,
    ⟨1910895, 2056832, 24⟩,
    ⟨2056833, 2128816, 24⟩,
    ⟨2128817, 2163293, 24⟩,
    ⟨2163294, 2179619, 24⟩,
    ⟨2179620, 2187230, 24⟩,
    ⟨2187231, 2190821, 24⟩,
    ⟨2190822, 2192519, 24⟩,
    ⟨2192520, 2193327, 24⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit028Part02 {q : ℕ} (hlo : 2193328 ≤ q) (hhi : q < 2193951) :
    alekseyevHit q 24 := by
  have h : checkWindow 24 2193328 2193951 [
    ⟨2193328, 2193679, 24⟩,
    ⟨2193680, 2193833, 24⟩,
    ⟨2193834, 2193899, 24⟩,
    ⟨2193900, 2193929, 24⟩,
    ⟨2193930, 2193940, 24⟩,
    ⟨2193941, 2193944, 24⟩,
    ⟨2193945, 2193946, 24⟩,
    ⟨2193947, 2193949, 24⟩,
    ⟨2193950, 2193950, 24⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block028 : Segment := ⟨1145657, 2193950, 24⟩

theorem valid028 : validSegment block028 := by
  intro q hlo hhi
  change 1145657 ≤ q at hlo
  change q ≤ 2193950 at hhi
  change alekseyevHit q 24
  by_cases h00 : q < 1187483
  · exact hit028Part00 (by omega) h00
  by_cases h01 : q < 2193328
  · exact hit028Part01 (by omega) h01
  exact hit028Part02 (by omega) (by omega)

end NewtonInterval
