import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit024Part00 {q : ℕ} (hlo : 86912 ≤ q) (hhi : q < 96289) :
    alekseyevHit q 20 := by
  have h : checkWindow 20 86912 96289 [
    ⟨86912, 86914, 20⟩,
    ⟨86915, 86923, 20⟩,
    ⟨86924, 86944, 20⟩,
    ⟨86945, 86951, 20⟩,
    ⟨86952, 86967, 20⟩,
    ⟨86968, 87005, 20⟩,
    ⟨87006, 87098, 20⟩,
    ⟨87099, 87322, 20⟩,
    ⟨87323, 87780, 20⟩,
    ⟨87781, 88804, 20⟩,
    ⟨88805, 91093, 20⟩,
    ⟨91094, 96288, 20⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit024Part01 {q : ℕ} (hlo : 96289 ≤ q) (hhi : q < 165051) :
    alekseyevHit q 20 := by
  have h : checkWindow 20 96289 165051 [
    ⟨96289, 108621, 20⟩,
    ⟨108622, 136174, 20⟩,
    ⟨136175, 151065, 20⟩,
    ⟨151066, 158459, 20⟩,
    ⟨158460, 161977, 20⟩,
    ⟨161978, 163641, 20⟩,
    ⟨163642, 164415, 20⟩,
    ⟨164416, 164765, 20⟩,
    ⟨164766, 164936, 20⟩,
    ⟨164937, 165008, 20⟩,
    ⟨165009, 165038, 20⟩,
    ⟨165039, 165050, 20⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit024Part02 {q : ℕ} (hlo : 165051 ≤ q) (hhi : q < 165059) :
    alekseyevHit q 20 := by
  have h : checkWindow 20 165051 165059 [
    ⟨165051, 165056, 20⟩,
    ⟨165057, 165058, 20⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block024 : Segment := ⟨86912, 165058, 20⟩

theorem valid024 : validSegment block024 := by
  intro q hlo hhi
  change 86912 ≤ q at hlo
  change q ≤ 165058 at hhi
  change alekseyevHit q 20
  by_cases h00 : q < 96289
  · exact hit024Part00 (by omega) h00
  by_cases h01 : q < 165051
  · exact hit024Part01 (by omega) h01
  exact hit024Part02 (by omega) (by omega)

end NewtonInterval
