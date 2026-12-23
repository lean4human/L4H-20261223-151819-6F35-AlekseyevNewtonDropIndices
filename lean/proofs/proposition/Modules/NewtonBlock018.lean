import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit018Part00 {q : ℕ} (hlo : 6886 ≤ q) (hhi : q < 12520) :
    alekseyevHit q 16 := by
  have h : checkWindow 16 6886 12520 [
    ⟨6886, 6886, 16⟩,
    ⟨6887, 6889, 16⟩,
    ⟨6890, 6897, 16⟩,
    ⟨6898, 6916, 16⟩,
    ⟨6917, 6961, 16⟩,
    ⟨6962, 7064, 16⟩,
    ⟨7065, 7298, 16⟩,
    ⟨7299, 7841, 16⟩,
    ⟨7842, 9210, 16⟩,
    ⟨9211, 11090, 16⟩,
    ⟨11091, 12054, 16⟩,
    ⟨12055, 12519, 16⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit018Part01 {q : ℕ} (hlo : 12520 ≤ q) (hhi : q < 12909) :
    alekseyevHit q 16 := by
  have h : checkWindow 16 12520 12909 [
    ⟨12520, 12735, 16⟩,
    ⟨12736, 12831, 16⟩,
    ⟨12832, 12877, 16⟩,
    ⟨12878, 12896, 16⟩,
    ⟨12897, 12904, 16⟩,
    ⟨12905, 12907, 16⟩,
    ⟨12908, 12908, 16⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block018 : Segment := ⟨6886, 12908, 16⟩

theorem valid018 : validSegment block018 := by
  intro q hlo hhi
  change 6886 ≤ q at hlo
  change q ≤ 12908 at hhi
  change alekseyevHit q 16
  by_cases h00 : q < 12520
  · exact hit018Part00 (by omega) h00
  exact hit018Part01 (by omega) (by omega)

end NewtonInterval
