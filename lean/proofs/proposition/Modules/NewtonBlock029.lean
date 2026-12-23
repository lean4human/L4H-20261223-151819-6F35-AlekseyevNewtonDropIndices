import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit029Part00 {q : ℕ} (hlo : 2193951 ≤ q) (hhi : q < 2202901) :
    alekseyevHit q 25 := by
  have h : checkWindow 25 2193951 2202901 [
    ⟨2193951, 2193951, 25⟩,
    ⟨2193952, 2193952, 25⟩,
    ⟨2193953, 2193955, 25⟩,
    ⟨2193956, 2193964, 25⟩,
    ⟨2193965, 2193987, 25⟩,
    ⟨2193988, 2194037, 25⟩,
    ⟨2194038, 2194153, 25⟩,
    ⟨2194154, 2194419, 25⟩,
    ⟨2194420, 2194872, 25⟩,
    ⟨2194873, 2195918, 25⟩,
    ⟨2195919, 2198166, 25⟩,
    ⟨2198167, 2202900, 25⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit029Part01 {q : ℕ} (hlo : 2202901 ≤ q) (hhi : q < 4197043) :
    alekseyevHit q 25 := by
  have h : checkWindow 25 2202901 4197043 [
    ⟨2202901, 2213175, 25⟩,
    ⟨2213176, 2235239, 25⟩,
    ⟨2235240, 2283283, 25⟩,
    ⟨2283284, 2389423, 25⟩,
    ⟨2389424, 2633419, 25⟩,
    ⟨2633420, 3241517, 25⟩,
    ⟨3241518, 3724218, 25⟩,
    ⟨3724219, 3974335, 25⟩,
    ⟨3974336, 4097200, 25⟩,
    ⟨4097201, 4156044, 25⟩,
    ⟨4156045, 4183956, 25⟩,
    ⟨4183957, 4197042, 25⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit029Part02 {q : ℕ} (hlo : 4197043 ≤ q) (hhi : q < 4208696) :
    alekseyevHit q 25 := by
  have h : checkWindow 25 4197043 4208696 [
    ⟨4197043, 4203230, 25⟩,
    ⟨4203231, 4206121, 25⟩,
    ⟨4206122, 4207478, 25⟩,
    ⟨4207479, 4208071, 25⟩,
    ⟨4208072, 4208421, 25⟩,
    ⟨4208422, 4208576, 25⟩,
    ⟨4208577, 4208641, 25⟩,
    ⟨4208642, 4208672, 25⟩,
    ⟨4208673, 4208684, 25⟩,
    ⟨4208685, 4208688, 25⟩,
    ⟨4208689, 4208693, 25⟩,
    ⟨4208694, 4208695, 25⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit029Part03 {q : ℕ} (hlo : 4208696 ≤ q) (hhi : q < 4208697) :
    alekseyevHit q 25 := by
  have h : checkWindow 25 4208696 4208697 [
    ⟨4208696, 4208696, 25⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block029 : Segment := ⟨2193951, 4208696, 25⟩

theorem valid029 : validSegment block029 := by
  intro q hlo hhi
  change 2193951 ≤ q at hlo
  change q ≤ 4208696 at hhi
  change alekseyevHit q 25
  by_cases h00 : q < 2202901
  · exact hit029Part00 (by omega) h00
  by_cases h01 : q < 4197043
  · exact hit029Part01 (by omega) h01
  by_cases h02 : q < 4208696
  · exact hit029Part02 (by omega) h02
  exact hit029Part03 (by omega) (by omega)

end NewtonInterval
