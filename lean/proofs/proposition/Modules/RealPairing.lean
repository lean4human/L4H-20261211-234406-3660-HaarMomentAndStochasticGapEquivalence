import Target

/- The comparison of (F.93) and (F.94) in Monbroussou et al., Appendix F.10,
arXiv:2309.15547v4. The pattern and stochastic argument adapt ElonSG's EC25 work.
The real versus complex pairing obstruction also builds on AFE0. Both are CC BY 4.0.
https://github.com/lean4human/L4H-20261211-234511-EC25-BeamSplitterUnitaryDesignAtVarianceScale/blob/949e0fc45517f6e88da7d8df2ca98ca3c4c13929/lean/proofs/proposition/Modules/SlotSymmetry.lean
https://github.com/lean4human/L4H-20261211-234612-AFE0-PolynomialRepetitionsForBeamSplitterUnitaryDesign/blob/bf5eb87ba27c49a0c5ce6ea0d1e22a791658f0cf/lean/proofs/proposition/Modules/SlotSymmetry.lean
https://creativecommons.org/licenses/by/4.0/
Here the gates use continuous integrals. An additional invariant gives norm at least one. -/
noncomputable section
open Matrix
open scoped BigOperators Interval
namespace BS
variable {n : ℕ}

/- The complete pattern and the stochastic eigenvalue estimate. -/
abbrev Config (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
abbrev Quad (n k : ℕ) := Config n k × Config n k × Config n k × Config n k
def swapConfig {n k : ℕ} (a b : Fin n) (s : Config n k) : Config n k :=
    ⟨s.val.map (Equiv.swap a b).toEmbedding, by
      simpa only [Finset.card_map] using s.property⟩
def gateEntry {n k : ℕ} (fermionic : Bool) (a b : Fin n) (θ : ℝ)
      (s t : Config n k) : ℝ :=
    let swapped := swapConfig a b t
    if swapped = t then
      if s = t then 1 else 0
    else if s = t then
      Real.cos θ
    else if s = swapped then
      let orientedSign : ℝ := if a ∈ t.val then 1 else -1
      let between := t.val.filter (fun q => min a b < q ∧ q < max a b)
      let paritySign : ℝ := if fermionic = true ∧ between.card % 2 = 1 then -1 else 1
      orientedSign * paritySign * Real.sin θ
    else 0
def momentGate {n k : ℕ} (fermionic : Bool) (e : Fin n × Fin n) :
      Matrix (Quad n k) (Quad n k) ℂ :=
    fun p q =>
      let integrand (θ : ℝ) : ℝ :=
        let entry := gateEntry fermionic e.1 e.2 θ
        entry p.1 q.1 * entry p.2.1 q.2.1 *
          entry p.2.2.1 q.2.2.1 * entry p.2.2.2 q.2.2.2
      Complex.ofReal
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), integrand θ ∂MeasureTheory.volume) /
          (2 * Real.pi))
def haarMoment (n k : ℕ) : Matrix (Quad n k) (Quad n k) ℂ :=
    let d : ℂ := Fintype.card (Config n k)
    let straight (p : Quad n k) : ℂ :=
      if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then 1 else 0
    let crossed (p : Quad n k) : ℂ :=
      if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then 1 else 0
    fun p q =>
      (straight p * straight q + crossed p * crossed q -
        (straight p * crossed q + crossed p * straight q) / d) / (d ^ 2 - 1)
def stochasticGate {n k : ℕ} (e : Fin n × Fin n) :
      Matrix (Config n k) (Config n k) ℂ :=
    fun s t => (if s = t then 1 / 2 else 0) +
      (if s = swapConfig e.1 e.2 t then 1 / 2 else 0)
def inversePolynomial (bound : ℕ → ℝ → Prop) : Prop :=
    ∃ (c : ℝ) (b N : ℕ), 0 < c ∧ ∀ n ≥ N, bound n (c / (n : ℝ) ^ b)

abbrev X (n : ℕ) := Config n 1
abbrev Gate (n : ℕ) := Fin n × Fin n

def single (a : Fin n) : X n := ⟨{a}, by simp⟩

lemma singleton (x : X n) : ∃ a, x = single a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp x.property
  exact ⟨a, Subtype.ext ha⟩

theorem dimension (n : ℕ) : Fintype.card (X n) = n := by
  refine (Fintype.card_congr (Equiv.ofBijective (@single n) ⟨?_, ?_⟩)).symm.trans (Fintype.card_fin n)
  · intro i j h
    exact Finset.singleton_injective (congrArg Subtype.val h)
  · intro x
    obtain ⟨a,rfl⟩ := singleton x
    exact ⟨a,rfl⟩

/- Use all ordered distinct pairs. Every gate averages the two incident coordinates. -/
def pattern (n : ℕ) : List (Gate n) :=
  (Finset.univ.filter (fun g : Gate n => g.1 ≠ g.2)).toList

lemma edge {a b : Fin n} (h : a ≠ b) : (a,b) ∈ pattern n := by
  simp [pattern,h]

theorem joined (n : ℕ) (hn : 2 ≤ n) : (∀ e ∈ pattern n, e.1 ≠ e.2) ∧
    (SimpleGraph.fromRel (fun a b => (a,b) ∈ pattern n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  constructor
  · intro g hg
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2
  constructor
  intro a b
  by_cases he : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.fromRel_adj]
  exact ⟨he,Or.inl (edge he)⟩

theorem length_bound (n : ℕ) : (pattern n).length ≤ 2 * n ^ 2 := by
  rw [pattern,Finset.length_toList]
  apply (Finset.card_filter_le _ _).trans
  simp [Gate,pow_two,mul_comm]
  omega

def flip (g : Gate n) (x : X n) := swapConfig g.1 g.2 x

lemma flip_single (g : Gate n) (a : Fin n) :
    flip g (single a) = single (Equiv.swap g.1 g.2 a) := by
  apply Subtype.ext
  simp [flip,swapConfig,single]

lemma twice (g : Gate n) : Function.Involutive (flip g) := by
  intro x
  obtain ⟨a,rfl⟩ := singleton x
  simp [flip_single]

def avg (g : Gate n) (v : X n → ℂ) (i : X n) := (v i + v (flip g i)) / 2

lemma step (g : Gate n) (v : X n → ℂ) : stochasticGate g *ᵥ v = avg g v := by
  funext i
  have h (x : X n) : i = swapConfig g.1 g.2 x ↔ flip g i = x := by
    change i = flip g x ↔ _
    exact (twice g).eq_iff.symm
  simp only [stochasticGate,mulVec,dotProduct,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,h,Fintype.sum_ite_eq,avg]
  ring

def energy (v : X n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma loss (g : Gate n) (v : X n → ℂ) :
    energy (avg g v) + energy (v - avg g v) = energy v := by
  let e : Equiv.Perm (X n) := ⟨flip g,flip g,twice g,twice g⟩
  have he : ∑ i, ‖v (flip g i)‖ ^ 2 = energy v := Equiv.sum_comp e (fun i => ‖v i‖^2)
  have hu : 2 * (energy (avg g v) + energy (v - avg g v)) =
      energy v + ∑ i, ‖v (flip g i)‖ ^ 2 := by
    unfold energy
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.sub_apply,avg, show v i - (v i + v (flip g i)) / 2 =
      (v i - v (flip g i)) / 2 by ring]
    simp only [norm_div,Complex.norm_ofNat]
    linarith [parallelogram_law_with_norm ℂ (v i) (v (flip g i))]
  linarith

/- Every pair meets, and each coordinate moves by at most the square root of the total loss per step. -/
def stochasticPattern (n : ℕ) (gs : List (Gate n)) : Matrix (X n) (X n) ℂ :=
  (gs.map (stochasticGate (k := 1))).reverse.prod

def act (gs : List (Gate n)) (v : X n → ℂ) := stochasticPattern n gs *ᵥ v

lemma cons_act (g : Gate n) (gs : List (Gate n)) (v : X n → ℂ) :
    act (g :: gs) v = act gs (avg g v) := by
  simp only [act,stochasticPattern,List.map_cons,List.reverse_cons,
    List.prod_append,List.prod_singleton,← mulVec_mulVec,step]

lemma part_le (v : X n → ℂ) (i : X n) : ‖v i‖^2 ≤ energy v :=
  Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma dec (gs : List (Gate n)) (v : X n → ℂ) : energy (act gs v) ≤ energy v := by
  induction gs generalizing v with
  | nil => simp [act,stochasticPattern]
  | cons g gs ih =>
    rw [cons_act]
    have h : 0 ≤ energy (v - avg g v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [loss g v,ih (avg g v)]

lemma pair_bound (gs : List (Gate n)) (v : X n → ℂ) (R : ℝ) (hr : 0 ≤ R)
    (h : energy v - energy (act gs v) ≤ R^2) {g : Gate n} (hg : g ∈ gs) (i : X n) :
    ‖v i - v (flip g i)‖ ≤ 2 * gs.length * R := by
  induction gs generalizing v with
  | nil => simp at hg
  | cons f gs ih =>
    rw [cons_act] at h
    have hx := loss f v
    have h1 : energy (v - avg f v) ≤ R^2 := by linarith [dec gs (avg f v)]
    have hd (a : X n) : ‖v a - avg f v a‖ ≤ R := by
      have hle := (part_le _ a).trans h1
      rw [Pi.sub_apply] at hle
      exact le_of_sq_le_sq hle hr
    have mid : ‖avg f v i - avg f v (flip g i)‖ ≤ 2 * gs.length * R := by
      rcases List.mem_cons.mp hg with he|ht
      · subst g
        rw [show avg f v (flip f i) = avg f v i by
          unfold avg
          rw [twice f i,add_comm],sub_self,norm_zero]
        positivity
      have hp : 0 ≤ energy (v - avg f v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact ih _ (by linarith) ht
    have h2 := norm_sub_le_norm_sub_add_norm_sub (v i) (avg f v i) (v (flip g i))
    have h3 := norm_sub_le_norm_sub_add_norm_sub (avg f v i) (avg f v (flip g i)) (v (flip g i))
    rw [norm_sub_rev (avg f v (flip g i))] at h3
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h2,h3,hd i,hd (flip g i),mid]

lemma spread (v : X n → ℂ) (hv : ∑ i, v i = 0) (hn : 2 ≤ n) (R : ℝ) (hr : 0 ≤ R)
    (h : energy v - energy (act (pattern n) v) ≤ R^2) (i : X n) :
    ‖v i‖ ≤ 4 * (n:ℝ)^2 * R := by
  have hc : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb (j : X n) : ‖v i - v j‖ ≤ 4 * (n:ℝ)^2 * R := by
    obtain ⟨a,rfl⟩ := singleton i
    obtain ⟨b,rfl⟩ := singleton j
    by_cases he : a = b
    · subst b
      rw [sub_self,norm_zero]
      positivity
    have hu := pair_bound _ v R hr h (edge he) (single a)
    simp only [flip_single,Equiv.swap_apply_left] at hu
    have hl : ((pattern n).length:ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast length_bound n
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  have he := (norm_sum_le (Finset.univ : Finset (X n)) (fun j => v i - v j)).trans
    (Finset.sum_le_sum (fun j _ => hb j))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,dimension,hv,sub_zero,
    nsmul_eq_mul,norm_mul,Complex.norm_natCast] at he
  exact (mul_le_mul_iff_right₀ hc).mp he

/- The zero-sum condition converts the pairwise estimate to a polynomial eigenvalue gap. -/
theorem bound (hn : 2 ≤ n) (v : X n → ℂ) (hv : ∑ i, v i = 0) :
    energy v ≤ 16 * (n:ℝ)^5 * (energy v - energy (act (pattern n) v)) := by
  let D := energy v - energy (act (pattern n) v)
  have hd : 0 ≤ D := sub_nonneg.mpr (dec _ _)
  have hh (i : X n) : ‖v i‖^2 ≤ (4*(n:ℝ)^2*Real.sqrt D)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (spread v hv hn _ (Real.sqrt_nonneg _)
      (Real.sq_sqrt hd).symm.le i) 2
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,dimension,nsmul_eq_mul,mul_pow,Real.sq_sqrt hd]
  unfold D
  exact le_of_eq (by ring)

theorem gap (hn : 2 ≤ n) (μ : ℂ) (v : X n → ℂ) (hnz : v ≠ 0)
    (hv : ∑ i, v i = 0) (he : stochasticPattern n (pattern n) *ᵥ v = μ • v) :
    1 ≤ 32 * (n:ℝ)^5 * (1 - ‖μ‖) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hnz
  have hp : 0 < energy v := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hj) 2) (part_le v j)
  have hu : energy (act (pattern n) v) = ‖μ‖^2 * energy v := by
    rw [act,he]
    simp only [energy,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  have h := bound hn v hv
  rw [hu] at h
  have hb : 1 ≤ 16 * (n:ℝ)^5 * (1 - ‖μ‖^2) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h]
  have hx := mul_nonneg (show 0 ≤ 16 * (n:ℝ)^5 by positivity) (sq_nonneg (1-‖μ‖))
  linarith only [hb,hx]


def stochasticBound := inversePolynomial (fun n gap => 2 ≤ n → 1 < n →
  ∀ (μ : ℂ) (v : X n → ℂ), v ≠ 0 → (∑ s, v s) = 0 →
    stochasticPattern n (pattern n) *ᵥ v = μ • v → ‖μ‖ ≤ 1 - gap)

theorem stochastic_ok : stochasticBound := by
  refine ⟨1/32,5,2,by norm_num,?_⟩
  intro n _ hn _ μ v hnz hv he
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [gap hn μ v hnz hv he]

/- For weight one, every real gate fixes all but the two endpoint coordinates. -/
abbrev E (a b : Fin n) (t : ℝ) : X n → X n → ℝ := gateEntry false a b t

lemma sing_inj {a b : Fin n} : single a = single b ↔ a = b := by
  constructor
  · intro e
    exact Finset.singleton_injective (congrArg Subtype.val e)
  exact congrArg single

lemma col_a {a b : Fin n} (hab : a ≠ b) (t : ℝ) (i : X n) :
    E a b t i (single a) =
    if i = single a then Real.cos t else if i = single b then Real.sin t else 0 := by
  have he : swapConfig a b (single a) = single b := by
    simpa [flip] using flip_single (a,b) a
  simp [E,gateEntry,he,sing_inj,Ne.symm hab,show a ∈ (single a).val by simp [single] ]

lemma col_b {a b : Fin n} (hab : a ≠ b) (t : ℝ) (i : X n) :
    E a b t i (single b) =
    if i = single b then Real.cos t else if i = single a then -Real.sin t else 0 := by
  have he : swapConfig a b (single b) = single a := by
    simpa [flip] using flip_single (a,b) b
  simp [E,gateEntry,he,sing_inj,hab,show a ∉ (single b).val by simp [single,hab] ]

lemma dot_row {a b : Fin n} (hab : a ≠ b) (t : ℝ) (i : X n) (f : X n → ℝ) :
    ∑ x, E a b t i x * f x =
    if i = single a then Real.cos t * f (single a) - Real.sin t * f (single b)
    else if i = single b then Real.sin t * f (single a) + Real.cos t * f (single b)
    else f i := by
  have eq (x : X n) : E a b t i x =
      if i = single a then
        (if single a = x then Real.cos t else 0) - (if single b = x then Real.sin t else 0)
      else if i = single b then
        (if single a = x then Real.sin t else 0) + (if single b = x then Real.cos t else 0)
      else if i = x then 1 else 0 := by
    by_cases h : x = single a
    · subst x
      rw [col_a hab]
      simp [sing_inj,Ne.symm hab]
      split_ifs <;> rfl
    by_cases k : x = single b
    · subst x
      rw [col_b hab]
      by_cases hi : i = single a
      · subst i
        simp [sing_inj,hab]
      simp [sing_inj,hab,hi]
      split_ifs <;> rfl
    have hx : swapConfig a b x = x := by
      obtain ⟨c,rfl⟩ := singleton x
      have ca := mt sing_inj.mpr h
      have cb := mt sing_inj.mpr k
      simpa [flip,Equiv.swap_apply_of_ne_of_ne ca cb] using flip_single (a,b) c
    simp only [E,gateEntry,hx,ite_true,Ne.symm h,Ne.symm k,ite_false]
    split_ifs <;> simp_all
  simp only [eq]
  by_cases hi : i = single a
  · simp [hi,sub_mul,ite_mul,Finset.sum_sub_distrib]
  by_cases hj : i = single b
  · simp [hj,add_mul,ite_mul,Finset.sum_add_distrib,sing_inj,Ne.symm hab]
  simp [hi,hj,ite_mul]

theorem orthogonal {a b : Fin n} (hab : a ≠ b) (t : ℝ) (i j : X n) :
    ∑ x, E a b t i x * E a b t j x = if i = j then 1 else 0 := by
  rw [dot_row hab t i (E a b t j)]
  by_cases hi : i = single a
  · subst i
    rw [ite_eq_left rfl,col_a hab,col_b hab]
    by_cases hj : j = single a
    · subst j
      simp [sing_inj,hab]
      nlinarith [Real.sin_sq_add_cos_sq t]
    by_cases hk : j = single b
    · subst j
      simp [sing_inj,hab,Ne.symm hab,mul_comm]
    simp [hj,hk,Ne.symm hj]
  rw [ite_eq_right hi]
  by_cases hk : i = single b
  · subst i
    rw [ite_eq_left rfl,col_a hab,col_b hab]
    by_cases hj : j = single a
    · subst j
      simp [sing_inj,hab,Ne.symm hab,mul_comm]
    by_cases hl : j = single b
    · subst j
      simp [sing_inj,Ne.symm hab]
      nlinarith [Real.sin_sq_add_cos_sq t]
    simp [hj,hl,Ne.symm hl]
  have hx : swapConfig a b i = i := by
    obtain ⟨c,rfl⟩ := singleton i
    simpa [flip,Equiv.swap_apply_of_ne_of_ne (mt sing_inj.mpr hi) (mt sing_inj.mpr hk)] using
      flip_single (a,b) c
  simp [hk,E,gateEntry,hx,eq_comm]

/- Subtract the two complex pairings from a multiple of the additional real pairing. -/
abbrev Q (n : ℕ) := Quad n 1

def extra (u : Q n) : ℝ := if u.1 = u.2.1 ∧ u.2.2.1 = u.2.2.2 then 1 else 0
def straight (u : Q n) : ℝ := if u.1 = u.2.2.1 ∧ u.2.1 = u.2.2.2 then 1 else 0
def crossed (u : Q n) : ℝ := if u.1 = u.2.2.2 ∧ u.2.1 = u.2.2.1 then 1 else 0
def w (u : Q n) := ((n:ℝ)+1) * extra u - straight u - crossed u
def W (u : Q n) : ℂ := w u

lemma contract_s (f : Q n → ℝ) :
    ∑ u, f u * extra u = ∑ i, ∑ j, f (i,i,j,j) := by
  simp [Fintype.sum_prod_type,extra,ite_and,mul_ite,Finset.sum_ite_irrel]

lemma contract_p (f : Q n → ℝ) :
    ∑ u, f u * straight u = ∑ i, ∑ j, f (i,j,i,j) := by
  simp [Fintype.sum_prod_type,straight,ite_and,mul_ite,Finset.sum_ite_irrel]

lemma contract_q (f : Q n → ℝ) :
    ∑ u, f u * crossed u = ∑ i, ∑ j, f (i,j,j,i) := by
  simp [Fintype.sum_prod_type,crossed,ite_and,mul_ite]

def tensor (a b : Fin n) (p u : Q n) (t : ℝ) : ℝ :=
  E a b t p.1 u.1 * E a b t p.2.1 u.2.1 * E a b t p.2.2.1 u.2.2.1 *
    E a b t p.2.2.2 u.2.2.2

lemma double (a b : Fin n) (h : a ≠ b) (t : ℝ) (i j k l : X n) :
    (∑ x, ∑ y, E a b t i x * E a b t j x * (E a b t k y * E a b t l y)) =
    if i = j ∧ k = l then 1 else 0 := by
  rw [← Finset.sum_mul_sum,orthogonal h,orthogonal h]
  simp [ite_and]
  split_ifs <;> rfl

lemma fixed {a b : Fin n} (h : a ≠ b) (p : Q n) (t : ℝ) :
    ∑ u, tensor a b p u t * w u = w p := by
  let f (u : Q n) := tensor a b p u t
  have hs : ∑ u, f u * extra u = extra p := by
    rw [contract_s,extra,← double a b h t]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [f,tensor]
    ring
  have hp : ∑ u, f u * straight u = straight p := by
    rw [contract_p,straight,← double a b h t]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [f,tensor]
    ring
  have hq : ∑ u, f u * crossed u = crossed p := by
    rw [contract_q,crossed,← double a b h t]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [f,tensor]
    ring
  change ∑ u, f u * w u = _
  simp only [w,mul_sub,mul_left_comm (f _) ((n:ℝ)+1),Finset.sum_sub_distrib,
    ← Finset.mul_sum,hs,hp,hq]

lemma cancel_p (n : ℕ) : ∑ u : Q n, straight u * w u = 0 := by
  simp_rw [mul_comm (straight _) (w _)]
  rw [contract_p]
  simp [w,straight,extra,crossed,eq_comm,Finset.sum_sub_distrib]

lemma cancel_q (n : ℕ) : ∑ u : Q n, crossed u * w u = 0 := by
  simp_rw [mul_comm (crossed _) (w _)]
  rw [contract_q]
  simp [w,straight,extra,crossed,eq_comm,Finset.sum_sub_distrib]

/- The integral and every product preserve the vector. Both Haar contractions vanish. -/
open MeasureTheory

lemma entry_cont (a b : Fin n) (i j : X n) : Continuous (fun t => E a b t i j) := by
  simp only [E,gateEntry]
  split_ifs <;> fun_prop

lemma mean_fixed {a b : Fin n} (h : a ≠ b) (p : Q n) :
    ∑ u, ((∫ t in (0:ℝ)..2*Real.pi, tensor a b p u t) / (2*Real.pi)) * w u = w p := by
  have hc (u : Q n) : Continuous (fun t => tensor a b p u t * w u) :=
    ((((entry_cont a b _ _).mul (entry_cont a b _ _)).mul (entry_cont a b _ _)).mul
      (entry_cont a b _ _)).mul continuous_const
  have hi := intervalIntegral.integral_finsetSum (μ := volume) (a := (0:ℝ)) (b := 2*Real.pi)
    (s := Finset.univ) (f := fun u t => tensor a b p u t * w u)
    (fun u _ => (hc u).intervalIntegrable _ _)
  simp only [fixed h, intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_mul_const] at hi
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← hi]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem gate_fixed {e : Gate n} (h : e.1 ≠ e.2) :
    momentGate (k := 1) false e *ᵥ W = W := by
  funext p
  change ∑ u, (Complex.ofReal ((∫ t in (0:ℝ)..2*Real.pi, tensor e.1 e.2 p u t) /
    (2*Real.pi))) * Complex.ofReal (w u) = Complex.ofReal (w p)
  rw [← mean_fixed h p]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

def M (n : ℕ) : Matrix (Q n) (Q n) ℂ :=
  ((pattern n).map (momentGate (k := 1) false)).reverse.prod

theorem pattern_fixed (n : ℕ) (hn : 2 ≤ n) : M n *ᵥ W = W := by
  suffices ∀ l : List (Gate n), (∀ e ∈ l, e.1 ≠ e.2) →
      (l.map (momentGate (k := 1) false)).reverse.prod *ᵥ W = W from
    this (pattern n) (joined n hn).1
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro hl
    rw [List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton,
      ← mulVec_mulVec,gate_fixed (hl e (by simp))]
    exact ih (fun g hg => hl g (List.mem_cons_of_mem e hg))

lemma haar_entry (p u : Q n) :
    haarMoment n 1 p u =
      (((straight p:ℂ) * straight u + (crossed p:ℂ) * crossed u) -
        ((straight p:ℂ) * crossed u + (crossed p:ℂ) * straight u) /
        (Fintype.card (X n):ℂ)) / ((Fintype.card (X n):ℂ)^2 - 1) := by
  simp only [haarMoment,straight,crossed,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero]

theorem haar_zero (n : ℕ) : haarMoment n 1 *ᵥ W = 0 := by
  have hp : ∑ u : Q n, (straight u:ℂ) * W u = 0 := by
    simp only [W,← Complex.ofReal_mul,← Complex.ofReal_sum,cancel_p,Complex.ofReal_zero]
  have hq : ∑ u : Q n, (crossed u:ℂ) * W u = 0 := by
    simp only [W,← Complex.ofReal_mul,← Complex.ofReal_sum,cancel_q,Complex.ofReal_zero]
  funext p
  simp only [mulVec,dotProduct,haar_entry,div_mul_eq_mul_div,sub_mul,add_mul,mul_assoc,
    ← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp,hq,
    mul_zero,add_zero,zero_div,sub_zero,Pi.zero_apply]

/- The difference has eigenvalue negative one on a nonzero vector. -/
lemma positive (hn : 2 ≤ n) : 0 < ∑ i : Q n, ‖W i‖^2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have h : single a ≠ single b := mt sing_inj.mp
    (fun he => Nat.zero_ne_one (congrArg Fin.val he))
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ?_
  refine ⟨(single a,single a,single b,single b),Finset.mem_univ _,?_⟩
  have he : w (single a,single a,single b,single b) = (n:ℝ) + 1 := by
    simp [w,extra,straight,crossed,h]
  rw [W,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  positivity

theorem no_gap : ¬ inversePolynomial (fun n gap => 2 ≤ n → 1 < n →
    ∀ v : Q n → ℂ, ∑ p, ‖((haarMoment n 1 - M n) *ᵥ v) p‖^2 ≤
      Real.exp (-gap)^2 * ∑ p, ‖v p‖^2) := by
  rintro ⟨c,b,N,hc,h⟩
  let n := N+2
  have hn : 2 ≤ n := by unfold n; omega
  have e := h n (by unfold n; omega) hn hn W
  rw [sub_mulVec, haar_zero,pattern_fixed n hn,zero_sub] at e
  simp only [Pi.neg_apply,norm_neg] at e
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl : Real.exp (-(c/(n:ℝ)^b)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h2 := pow_lt_one₀ (Real.exp_pos _).le hl (by decide : (2:ℕ) ≠ 0)
  exact (not_lt.mpr e) (mul_lt_of_lt_one_left (positive hn) h2)

theorem size_ok : ∃ (C : ℝ) (a N : ℕ), 0 < C ∧ ∀ n ≥ N,
    ((pattern n).length : ℝ) ≤ C * (n : ℝ) ^ a := by
  refine ⟨2,2,0,by norm_num,?_⟩
  intro n _
  exact_mod_cast length_bound n

end BS
