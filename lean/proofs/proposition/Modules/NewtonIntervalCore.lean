import Target
import Mathlib

namespace NewtonInterval

def err (q d : ℕ) : ℕ := d^2 / (2 * (q+d))

theorem step_add (q d : ℕ) (hq : 0 < q) :
    alekseyevStep q (q+d) = q + err q d := by
  let x := q+d
  have hx : 0 < x := by dsimp [x]; omega
  have hden : 0 < x*2 := Nat.mul_pos hx (by decide)
  have h₁ : (x^2 + q^2) / x = q^2/x + x := by
    simp only [pow_two]
    rw [add_comm, Nat.add_mul_div_left _ _ hx]
  have h₂ : x^2 + q^2 = d^2 + (x*2)*q := by
    dsimp [x]
    ring
  unfold alekseyevStep err
  change (x+q^2/x)/2 = q + d^2/(2*x)
  rw [add_comm x, ← h₁, Nat.div_div_eq_div_mul, h₂, Nat.add_mul_div_left _ _ hden,
    mul_comm x 2, add_comm]

private theorem err_mono_right (q : ℕ) (hq : 0 < q) {i j : ℕ} (hij : i ≤ j) :
    err q i ≤ err q j := by
  have hdi : 0 < 2*(q+i) := by omega
  have hdj : 0 < 2*(q+j) := by omega
  have hcross : i^2 * (2*(q+j)) ≤ j^2 * (2*(q+i)) := by
    have hp := Nat.pow_le_pow_left hij 2
    have h₁ := Nat.mul_le_mul_left (2*q) hp
    have h₂ := Nat.mul_le_mul_left (2*i*j) hij
    calc
      i^2 * (2*(q+j)) = (2*q)*i^2 + (2*i*j)*i := by ring
      _ ≤ (2*q)*j^2 + (2*i*j)*j := Nat.add_le_add h₁ h₂
      _ = j^2 * (2*(q+i)) := by ring
  unfold err
  apply (Nat.le_div_iff_mul_le hdj).mpr
  apply Nat.le_of_mul_le_mul_right (c := 2*(q+i)) _ hdi
  calc
    (i^2/(2*(q+i))) * (2*(q+j)) * (2*(q+i)) =
        ((i^2/(2*(q+i))) * (2*(q+i))) * (2*(q+j)) := by ring
    _ ≤ i^2 * (2*(q+j)) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ j^2 * (2*(q+i)) := hcross

private theorem err_antitone_left {q r : ℕ} (hq : 0 < q) (hqr : q ≤ r) (d : ℕ) :
    err r d ≤ err q d := by
  unfold err
  exact Nat.div_le_div_left (by omega) (by omega)

private theorem iterate_err_compare {q r a b : ℕ} (hq : 0 < q) (hqr : q ≤ r)
    (hab : a ≤ b) (n : ℕ) :
    (err r)^[n] a ≤ (err q)^[n] b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (err_antitone_left hq hqr _).trans (err_mono_right q hq ih)

private theorem iterate_step_add (q : ℕ) (hq : 0 < q) (d n : ℕ) :
    (alekseyevStep q)^[n] (q+d) = q+(err q)^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_add q _ hq]

private theorem iterate_zero (q n : ℕ) : (err q)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [err]

private theorem initial_mono {a b : ℕ} (h : a ≤ b) : a^2-a ≤ b^2-b := by
  simp only [pow_two]
  rw [← Nat.mul_sub_one, ← Nat.mul_sub_one]
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

theorem hit_of_bounds {lo hi q t : ℕ} (hlo : 0 < lo) (hqlo : lo ≤ q)
    (hqhi : q ≤ hi) (ht : 0 < t)
    (hbelow : 0 < (err hi)^[t-1] (lo^2-lo))
    (habove : (err lo)^[t] (hi^2-hi) = 0) : alekseyevHit q t := by
  have hq : 0 < q := by omega
  have hsq : q ≤ q^2 := by
    simpa [pow_two] using (Nat.le_mul_of_pos_right q hq)
  have hinit : q+(q^2-q) = q^2 := Nat.add_sub_of_le hsq
  have hexact (n : ℕ) :
      (alekseyevStep q)^[n] (q^2) = q+(err q)^[n] (q^2-q) := by
    conv_lhs => rw [← hinit]
    exact iterate_step_add q hq _ n
  have hzero : (err q)^[t] (q^2-q) = 0 := by
    have hu := iterate_err_compare hlo hqlo (initial_mono hqhi) t
    omega
  refine ⟨by rw [hexact, hzero, add_zero], ?_⟩
  intro i hi he
  rw [hexact] at he
  have hzeroi : (err q)^[i] (q^2-q) = 0 := by omega
  have happears : (err q)^[t-1] (q^2-q) = 0 := by
    rw [show t-1 = (t-1-i)+i by omega, Function.iterate_add_apply, hzeroi, iterate_zero]
  have hl := iterate_err_compare hq hqhi (initial_mono hqlo) (t-1)
  omega

theorem one_hit : alekseyevHit 1 0 := by simp [alekseyevHit]

structure Segment where
  lo : ℕ
  hi : ℕ
  time : ℕ
  deriving Repr, DecidableEq

def validSegment (s : Segment) : Prop :=
  ∀ q, s.lo ≤ q → q ≤ s.hi → alekseyevHit q s.time

def certify (s : Segment) : Bool :=
  if s.time = 0 then decide (s.lo = 1 ∧ s.hi = 1)
  else decide (0 < s.lo ∧ 0 < (err s.hi)^[s.time-1] (s.lo^2-s.lo) ∧
    (err s.lo)^[s.time] (s.hi^2-s.hi) = 0)

theorem certify_sound (s : Segment) (hs : certify s = true) : validSegment s := by
  intro q hqlo hqhi
  unfold certify at hs
  split_ifs at hs with hz
  · obtain ⟨ha,hb⟩ := of_decide_eq_true hs
    have hq : q=1 := by omega
    simpa only [hq, hz] using one_hit
  · have ht : 0 < s.time := by omega
    obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hs
    exact hit_of_bounds ha hqlo hqhi ht hb hc

end NewtonInterval

namespace NewtonInterval

def checkWindow (time : ℕ) : ℕ → ℕ → List Segment → Bool
  | start, finish, [] => decide (start = finish)
  | start, finish, s :: ss =>
    decide (s.lo = start ∧ start ≤ s.hi ∧ s.time = time) &&
      certify s && checkWindow time (s.hi+1) finish ss

theorem checkWindow_sound {time start finish : ℕ} {parts : List Segment}
    (h : checkWindow time start finish parts = true) {q : ℕ} (hlo : start ≤ q)
    (hhi : q < finish) : alekseyevHit q time := by
  induction parts generalizing start with
  | nil =>
    have he : start = finish := of_decide_eq_true h
    omega
  | cons s ss ih =>
    simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hstart, _, ht⟩, hs⟩, hrest⟩ := h
    by_cases hq : q ≤ s.hi
    · have hh := certify_sound s hs q (hstart.symm ▸ hlo) hq
      rwa [ht] at hh
    · exact ih hrest (by omega)

theorem consistent_hit {q t u : ℕ} (ht : alekseyevHit q t) (hu : alekseyevHit q u) :
    t = u := by
  rcases lt_trichotomy t u with h | h | h
  · exact False.elim (hu.2 t h ht.1)
  · exact h
  · exact False.elim (ht.2 u h hu.1)

theorem drop_of_two_hits {q t u : ℕ} (hq : 0 < q) (ht : alekseyevHit q t)
    (hu : alekseyevHit (q+1) u) : alekseyevDrop q ↔ t = u+1 := by
  constructor
  · rintro ⟨_, v, hv₁, hv₂⟩
    rw [consistent_hit ht hv₁, consistent_hit hu hv₂]
  · intro he
    exact ⟨hq, u, he ▸ ht, hu⟩

def linked : ℕ → ℕ → List Segment → Bool
  | start, finish, [] => decide (start = finish)
  | start, finish, s :: ss =>
    decide (start = s.lo ∧ s.lo ≤ s.hi) && linked (s.hi+1) finish ss

def dropPositions : List Segment → List ℕ
  | s :: t :: rest =>
    if s.time = t.time+1 then s.hi :: dropPositions (t :: rest)
    else dropPositions (t :: rest)
  | _ => []

private theorem drops_ge_start {start finish q : ℕ} {parts : List Segment}
    (h : linked start finish parts = true) (hm : q ∈ dropPositions parts) :
    start ≤ q := by
  induction parts generalizing start with
  | nil => simp [dropPositions] at hm
  | cons s rest ih =>
    cases rest with
    | nil => simp [dropPositions] at hm
    | cons t rest =>
      change (decide (start = s.lo ∧ s.lo ≤ s.hi) && linked (s.hi+1) finish (t::rest)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      unfold dropPositions at hm
      split_ifs at hm
      · rcases List.mem_cons.mp hm with rfl | hp
        · omega
        · have hq := ih h.2 hp
          omega
      · have hq := ih h.2 hm
        omega

theorem dropPositions_sound {start finish : ℕ} {parts : List Segment}
    (h : linked start finish parts = true) (hv : ∀ s ∈ parts, validSegment s)
    {q : ℕ} (hq : 0 < q) (hl : start ≤ q) (hr : q+1 < finish) :
    alekseyevDrop q ↔ q ∈ dropPositions parts := by
  induction parts generalizing start with
  | nil =>
    have he : start = finish := of_decide_eq_true h
    omega
  | cons s rest ih =>
    have hs := hv s List.mem_cons_self
    have ht : ∀ t ∈ rest, validSegment t :=
      fun t ht => hv t (List.mem_cons_of_mem s ht)
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo,hsize⟩,hlink⟩ := h
    by_cases hen : q < s.hi
    · have hfirst := hs q (by omega) (by omega)
      have hsecond := hs (q+1) (by omega) (by omega)
      rw [drop_of_two_hits hq hfirst hsecond]
      have hn : q ∉ dropPositions (s::rest) :=
        fun hm => by
          cases rest with
          | nil => simp [dropPositions] at hm
          | cons t more =>
            unfold dropPositions at hm
            split_ifs at hm
            · rcases List.mem_cons.mp hm with hqhi | hm
              · omega
              · have := drops_ge_start hlink hm
                omega
            · have := drops_ge_start hlink hm
              omega
      simp [hn]
    · by_cases heq : q = s.hi
      · cases rest with
        | nil =>
          have hlast : s.hi+1 = finish := of_decide_eq_true hlink
          omega
        | cons t more =>
          have hside := hlink
          simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at hside
          have hfirst := hs q (by omega) (by omega)
          have hsecond := ht t List.mem_cons_self (q+1) (by omega) (by omega)
          have hnt : q ∉ dropPositions (t::more) := fun hm => by
            have := drops_ge_start hlink hm
            omega
          rw [drop_of_two_hits hq hfirst hsecond]
          by_cases htime : s.time = t.time+1
          · simp [dropPositions, htime, heq]
          · rw [dropPositions, ite_eq_right htime]
            exact iff_of_false htime hnt
      · have hrest := ih hlink ht (by omega)
        rw [hrest]
        cases rest with
        | nil => simp [dropPositions]
        | cons t more =>
          have hne : q ≠ s.hi := heq
          by_cases htime : s.time = t.time+1
          · simp [dropPositions, htime, hne]
          · simp [dropPositions, htime]

end NewtonInterval
