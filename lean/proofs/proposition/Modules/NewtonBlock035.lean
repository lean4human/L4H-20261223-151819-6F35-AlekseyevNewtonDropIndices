import Modules.NewtonIntervalCore

namespace NewtonInterval

theorem hit035Part00 {q : ℕ} (hlo : 29977910 ≤ q) (hhi : q < 29992815) :
    alekseyevHit q 29 := by
  have h : checkWindow 29 29977910 29992815 [
    ⟨29977910, 29977910, 29⟩,
    ⟨29977911, 29977912, 29⟩,
    ⟨29977913, 29977917, 29⟩,
    ⟨29977918, 29977930, 29⟩,
    ⟨29977931, 29977963, 29⟩,
    ⟨29977964, 29978036, 29⟩,
    ⟨29978037, 29978198, 29⟩,
    ⟨29978199, 29978565, 29⟩,
    ⟨29978566, 29979395, 29⟩,
    ⟨29979396, 29981256, 29⟩,
    ⟨29981257, 29984959, 29⟩,
    ⟨29984960, 29992814, 29⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit035Part01 {q : ℕ} (hlo : 29992815 ≤ q) (hhi : q < 56458910) :
    alekseyevHit q 29 := by
  have h : checkWindow 29 29992815 56458910 [
    ⟨29992815, 30009533, 29⟩,
    ⟨30009534, 30045258, 29⟩,
    ⟨30045259, 30120963, 29⟩,
    ⟨30120964, 30281821, 29⟩,
    ⟨30281822, 30625402, 29⟩,
    ⟨30625403, 31366084, 29⟩,
    ⟨31366085, 32994364, 29⟩,
    ⟨32994365, 36726240, 29⟩,
    ⟨36726241, 46073701, 29⟩,
    ⟨46073702, 51938749, 29⟩,
    ⟨51938750, 54966378, 29⟩,
    ⟨54966379, 56458909, 29⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit035Part02 {q : ℕ} (hlo : 56458910 ≤ q) (hhi : q < 57833062) :
    alekseyevHit q 29 := by
  have h : checkWindow 29 56458910 57833062 [
    ⟨56458910, 57179127, 29⟩,
    ⟨57179128, 57522846, 29⟩,
    ⟨57522847, 57686141, 29⟩,
    ⟨57686142, 57763779, 29⟩,
    ⟨57763780, 57800479, 29⟩,
    ⟨57800480, 57817726, 29⟩,
    ⟨57817727, 57826001, 29⟩,
    ⟨57826002, 57829984, 29⟩,
    ⟨57829985, 57831760, 29⟩,
    ⟨57831761, 57832551, 29⟩,
    ⟨57832552, 57832906, 29⟩,
    ⟨57832907, 57833061, 29⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

theorem hit035Part03 {q : ℕ} (hlo : 57833062 ≤ q) (hhi : q < 57833191) :
    alekseyevHit q 29 := by
  have h : checkWindow 29 57833062 57833191 [
    ⟨57833062, 57833134, 29⟩,
    ⟨57833135, 57833168, 29⟩,
    ⟨57833169, 57833182, 29⟩,
    ⟨57833183, 57833187, 29⟩,
    ⟨57833188, 57833188, 29⟩,
    ⟨57833189, 57833190, 29⟩
  ] = true := by decide +kernel
  exact checkWindow_sound h hlo hhi

def block035 : Segment := ⟨29977910, 57833190, 29⟩

theorem valid035 : validSegment block035 := by
  intro q hlo hhi
  change 29977910 ≤ q at hlo
  change q ≤ 57833190 at hhi
  change alekseyevHit q 29
  by_cases h00 : q < 29992815
  · exact hit035Part00 (by omega) h00
  by_cases h01 : q < 56458910
  · exact hit035Part01 (by omega) h01
  by_cases h02 : q < 57833062
  · exact hit035Part02 (by omega) h02
  exact hit035Part03 (by omega) (by omega)

end NewtonInterval
