import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit030Part00 {q : ℕ} (hlo : 4208697 ≤ q) (hhi : q < 4236289) :
    alekseyevHit q 26 := by
  have h : checkWindow 26 4208697 4236289 [
    ⟨4208697, 4208698, 26⟩,
    ⟨4208699, 4208703, 26⟩,
    ⟨4208704, 4208715, 26⟩,
    ⟨4208716, 4208742, 26⟩,
    ⟨4208743, 4208802, 26⟩,
    ⟨4208803, 4208943, 26⟩,
    ⟨4208944, 4209267, 26⟩,
    ⟨4209268, 4210006, 26⟩,
    ⟨4210007, 4211492, 26⟩,
    ⟨4211493, 4214677, 26⟩,
    ⟨4214678, 4221557, 26⟩,
    ⟨4221558, 4236288, 26⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit030Part01 {q : ℕ} (hlo : 4236289 ≤ q) (hhi : q < 8071262) :
    alekseyevHit q 26 := by
  have h : checkWindow 26 4236289 8071262 [
    ⟨4236289, 4267856, 26⟩,
    ⟨4267857, 4336051, 26⟩,
    ⟨4336052, 4485036, 26⟩,
    ⟨4485037, 4820335, 26⟩,
    ⟨4820336, 5621239, 26⟩,
    ⟨5621240, 6816985, 26⟩,
    ⟨6816986, 7462977, 26⟩,
    ⟨7462978, 7787148, 26⟩,
    ⟨7787149, 7944252, 26⟩,
    ⟨7944253, 8019202, 26⟩,
    ⟨8019203, 8054570, 26⟩,
    ⟨8054571, 8071261, 26⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit030Part02 {q : ℕ} (hlo : 8071262 ≤ q) (hhi : q < 8086121) :
    alekseyevHit q 26 := by
  have h : checkWindow 26 8071262 8086121 [
    ⟨8071262, 8079096, 26⟩,
    ⟨8079097, 8082786, 26⟩,
    ⟨8082787, 8084530, 26⟩,
    ⟨8084531, 8085422, 26⟩,
    ⟨8085423, 8085814, 26⟩,
    ⟨8085815, 8085985, 26⟩,
    ⟨8085986, 8086062, 26⟩,
    ⟨8086063, 8086095, 26⟩,
    ⟨8086096, 8086108, 26⟩,
    ⟨8086109, 8086112, 26⟩,
    ⟨8086113, 8086118, 26⟩,
    ⟨8086119, 8086120, 26⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit030Part03 {q : ℕ} (hlo : 8086121 ≤ q) (hhi : q < 8086122) :
    alekseyevHit q 26 := by
  have h : checkWindow 26 8086121 8086122 [
    ⟨8086121, 8086121, 26⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block030 : Segment := ⟨4208697, 8086121, 26⟩

theorem valid030 : validSegment block030 := by
  intro q hlo hhi
  change 4208697 ≤ q at hlo
  change q ≤ 8086121 at hhi
  change alekseyevHit q 26
  by_cases h00 : q < 4236289
  · exact hit030Part00 (by omega) h00
  by_cases h01 : q < 8071262
  · exact hit030Part01 (by omega) h01
  by_cases h02 : q < 8086121
  · exact hit030Part02 (by omega) h02
  exact hit030Part03 (by omega) (by omega)

end NewtonInterval
