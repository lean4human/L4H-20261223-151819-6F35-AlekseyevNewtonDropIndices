import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit016Part00 {q : ℕ} (hlo : 1986 ≤ q) (hhi : q < 3663) :
    alekseyevHit q 14 := by
  have h : checkWindow 14 1986 3663 [
    ⟨1986, 1986, 14⟩,
    ⟨1987, 1989, 14⟩,
    ⟨1990, 1997, 14⟩,
    ⟨1998, 2018, 14⟩,
    ⟨2019, 2063, 14⟩,
    ⟨2064, 2176, 14⟩,
    ⟨2177, 2449, 14⟩,
    ⟨2450, 3079, 14⟩,
    ⟨3080, 3404, 14⟩,
    ⟨3405, 3558, 14⟩,
    ⟨3559, 3629, 14⟩,
    ⟨3630, 3662, 14⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit016Part01 {q : ℕ} (hlo : 3663 ≤ q) (hhi : q < 3684) :
    alekseyevHit q 14 := by
  have h : checkWindow 14 3663 3684 [
    ⟨3663, 3675, 14⟩,
    ⟨3676, 3680, 14⟩,
    ⟨3681, 3682, 14⟩,
    ⟨3683, 3683, 14⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block016 : Segment := ⟨1986, 3683, 14⟩

theorem valid016 : validSegment block016 := by
  intro q hlo hhi
  change 1986 ≤ q at hlo
  change q ≤ 3683 at hhi
  change alekseyevHit q 14
  by_cases h00 : q < 3663
  · exact hit016Part00 (by omega) h00
  exact hit016Part01 (by omega) (by omega)

end NewtonInterval
