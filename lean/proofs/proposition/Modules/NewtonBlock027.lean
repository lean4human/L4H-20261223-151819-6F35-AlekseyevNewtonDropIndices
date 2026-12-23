import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit027Part00 {q : ℕ} (hlo : 599343 ≤ q) (hhi : q < 616634) :
    alekseyevHit q 23 := by
  have h : checkWindow 23 599343 616634 [
    ⟨599343, 599345, 23⟩,
    ⟨599346, 599352, 23⟩,
    ⟨599353, 599365, 23⟩,
    ⟨599366, 599396, 23⟩,
    ⟨599397, 599469, 23⟩,
    ⟨599470, 599547, 23⟩,
    ⟨599548, 599733, 23⟩,
    ⟨599734, 600167, 23⟩,
    ⟨600168, 601087, 23⟩,
    ⟨601088, 603060, 23⟩,
    ⟨603061, 607321, 23⟩,
    ⟨607322, 616633, 23⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit027Part01 {q : ℕ} (hlo : 616634 ≤ q) (hhi : q < 1145265) :
    alekseyevHit q 23 := by
  have h : checkWindow 23 616634 1145265 [
    ⟨616634, 637206, 23⟩,
    ⟨637207, 683818, 23⟩,
    ⟨683819, 796016, 23⟩,
    ⟨796017, 967066, 23⟩,
    ⟨967067, 1058725, 23⟩,
    ⟨1058726, 1104344, 23⟩,
    ⟨1104345, 1126251, 23⟩,
    ⟨1126252, 1136570, 23⟩,
    ⟨1136571, 1141416, 23⟩,
    ⟨1141417, 1143669, 23⟩,
    ⟨1143670, 1144747, 23⟩,
    ⟨1144748, 1145264, 23⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit027Part02 {q : ℕ} (hlo : 1145265 ≤ q) (hhi : q < 1145657) :
    alekseyevHit q 23 := by
  have h : checkWindow 23 1145265 1145657 [
    ⟨1145265, 1145487, 23⟩,
    ⟨1145488, 1145584, 23⟩,
    ⟨1145585, 1145624, 23⟩,
    ⟨1145625, 1145641, 23⟩,
    ⟨1145642, 1145650, 23⟩,
    ⟨1145651, 1145653, 23⟩,
    ⟨1145654, 1145655, 23⟩,
    ⟨1145656, 1145656, 23⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block027 : Segment := ⟨599343, 1145656, 23⟩

theorem valid027 : validSegment block027 := by
  intro q hlo hhi
  change 599343 ≤ q at hlo
  change q ≤ 1145656 at hhi
  change alekseyevHit q 23
  by_cases h00 : q < 616634
  · exact hit027Part00 (by omega) h00
  by_cases h01 : q < 1145265
  · exact hit027Part01 (by omega) h01
  exact hit027Part02 (by omega) (by omega)

end NewtonInterval
