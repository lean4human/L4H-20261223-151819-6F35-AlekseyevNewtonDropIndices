import Target
import Modules.NewtonAll

private theorem newtonPoint.hit (q t : ℕ) (h : NewtonInterval.certify ⟨q,q,t⟩ = true) :
    alekseyevHit q t :=
  NewtonInterval.certify_sound ⟨q,q,t⟩ h q (Nat.le_refl _) (Nat.le_refl _)

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro q hq hqhigh
    rw [← NewtonInterval.exact_entries]
    exact NewtonInterval.dropPositions_sound NewtonInterval.all_linked
      (fun _ h => NewtonInterval.valid_mem NewtonInterval.all_valid h) hq hq (by omega)
  · intro entry hm
    simp only [alekseyevEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨newtonPoint.hit 1984 14 (by decide +kernel),
        newtonPoint.hit 1985 13 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 45904 19 (by decide +kernel),
        newtonPoint.hit 45905 18 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 29977903 29 (by decide +kernel),
        newtonPoint.hit 29977904 28 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 226862248179812039 63 (by decide +kernel),
        newtonPoint.hit 226862248179812040 62 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 446296790519814655 64 (by decide +kernel),
        newtonPoint.hit 446296790519814656 63 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 1728559809418909171 66 (by decide +kernel),
        newtonPoint.hit 1728559809418909172 65 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 6701508294047630105 68 (by decide +kernel),
        newtonPoint.hit 6701508294047630106 67 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 101002758808388906869 72 (by decide +kernel),
        newtonPoint.hit 101002758808388906870 71 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 90301588682150969903661 82 (by decide +kernel),
        newtonPoint.hit 90301588682150969903662 81 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 178336877678380570906580 83 (by decide +kernel),
        newtonPoint.hit 178336877678380570906581 82 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 178336877678380570912544 83 (by decide +kernel),
        newtonPoint.hit 178336877678380570912545 82 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 10613823417787443078256323 89 (by decide +kernel),
        newtonPoint.hit 10613823417787443078256324 88 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 1255781892287261751206323215 96 (by decide +kernel),
        newtonPoint.hit 1255781892287261751206323216 95 (by decide +kernel)⟩
    · exact ⟨newtonPoint.hit 9730468973526866305515404627 99 (by decide +kernel),
        newtonPoint.hit 9730468973526866305515404628 98 (by decide +kernel)⟩
