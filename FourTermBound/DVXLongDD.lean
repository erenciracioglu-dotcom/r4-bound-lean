module

public import FourTermBound.DVDDFactorization

@[expose] public section

/-!
# The DD factorization on a box with long sides of any dimension

Written by Claude (step C4 for `SampleContacts`). Astra's `DD.Factorization`
is stated for the sample boxes of DH (`DI.Sample.Sides`: dimension 32, sides
between `N/2` and `N`, pairwise coprime). Its proof uses of these only that the
dimension is bounded and that every side is at least `N/2`. The statements
below repeat the last steps of that proof with these two hypotheses, for a box
of any dimension at most `b^290`; the bodies are those of `Volume.dimension`,
`Volume.long_edge`, `total_cost`, `ordered_entry`, `Packing.geometry`,
`pair_estimate`, `Geometry.scales` and `TwoScales.factor`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

variable {h u : Pt J.n} {v : Pt d} {M : ℕ}

variable {R K : ℝ}

open Volume

attribute [local irreducible] npowRec

/-- `total_cost` with the dimension of the box as a parameter. -/
lemma total_cost_dim (hm : (m:ℝ) ≤ R) (hd : (d:ℝ) ≤ R) (hr : 100 ≤ R) :
    cost m d R (2*exp (-(10*R))) + (2:ℝ)^d*exp (-(4*R)) < exp (-R) := by
  have hA : (m:ℝ) ≤ exp R := hm.trans (by linarith only [add_one_le_exp R])
  have h₁ := lifts_price hd
  have e8 : exp R * exp R * exp (-(10*R)) = exp (-(8*R)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have e3 : exp R * exp (-(4*R)) = exp (-(3*R)) := by
    rw [← exp_add]
    congr 1
    ring
  have m8 : exp (-(8*R)) ≤ exp (-(3*R)) := exp_le_exp.mpr (by linarith only [hr])
  have h9 : 9 * exp (-(3*R)) < exp (-R) := by
    have h2R : (9:ℝ) < exp (2*R) := by linarith only [hr,add_one_le_exp (2*R)]
    have h3 := mul_lt_mul_of_pos_right h2R (exp_pos (-(3*R)))
    rw [← exp_add] at h3
    have e : 2*R + -(3*R) = -R := by ring
    rw [e] at h3
    exact h3
  have t1 : (m:ℝ)*(2*(2*exp (-(10*R))))*(2:ℝ)^d ≤
      exp R*(2*(2*exp (-(10*R))))*exp R :=
    mul_le_mul (mul_le_mul_of_nonneg_right hA (by positivity)) h₁ (by positivity)
      (by positivity)
  have t2 : ((2:ℝ)^d+2^d)*(exp R*(2*exp (-(10*R)))) ≤
      (exp R+exp R)*(exp R*(2*exp (-(10*R)))) :=
    mul_le_mul_of_nonneg_right (add_le_add h₁ h₁) (by positivity)
  have t3 : (2:ℝ)^d*exp (-(4*R)) ≤ exp R*exp (-(4*R)) :=
    mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
  have s1 : exp R*(2*(2*exp (-(10*R))))*exp R = 4*(exp R*exp R*exp (-(10*R))) := by ring
  have s2 : (exp R+exp R)*(exp R*(2*exp (-(10*R)))) =
      4*(exp R*exp R*exp (-(10*R))) := by ring
  unfold cost
  linarith only [t1,t2,t3,s1,s2,e8,e3,m8,h9]

/-- `ordered_entry` for a box of any dimension at most `R`. -/
lemma ordered_entry_dim (hp : Polar G X Z P) (hy : Quadratic Z) (hφ : Amplitude φ R)
    (hr : 100 ≤ R) (hd : (d:ℝ) ≤ R) (hj : (J.n:ℝ) ≤ R)
    (hh : exp (-R) ≤ ‖observed J φ G X c Z‖)
    (he : 101*R ≤ B) (hs : 0 < s) (ht : 0 < t)
    (hz : Tube J X (lattice h p) s) (hw : Tube J X (lattice u v) t)
    (hn : Length s R N) (hm : Length t R M) (hl : N ≤ M) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp B ∧
      ∃ k : ℤ, |P (lattice h p) (lattice u v) - k/q| ≤ exp B*s*t := by
  have ha := (total_cost_dim hj hd hr).trans_le hh
  obtain ⟨x,w,hx⟩ := good_block hn.pos hφ (by positivity)
    (hz.step hw hs.le ht.le hn.pos hn.bound hm.bound) ha
  obtain ⟨q,hq,hb,k,hk⟩ := (hp.tested hy c h u p v x w).entry hn.pos
    (by linarith only [hr] : 10 ≤ 4*R) hn.long hl hx
  exact ⟨q,hq,hb.trans (exp_monotone (by linarith only [hr,he])),
    k,hn.precision hm hr he hs ht _ hk⟩

/-- `Volume.dimension` for a box of dimension at most `b^290`. -/
lemma dimension_dim (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290) (hd : (d:ℝ) ≤ b^290) :
    ((J.n+d:ℕ):ℝ) ≤ b^291 := by
  rw [Nat.cast_add]
  have h₀ : 1 ≤ b^290 := one_le_pow₀ (by linarith only [hb])
  linarith only [h₀,hJ,hd,DG.power_room hb (by decide : 290 < 291)]

/-- `Volume.long_edge` from a lower bound for every side alone. -/
lemma long_edge_dim (hb : 100 ≤ b) (hhalf : ∀ j, N ≤ 2*J.H j) (hN : b^200000 ≤ log N)
    (hk : K ≤ b^1220) (hl : L ≤ b^1220) (j : Fin J.n) :
    exp (L+K) < J.H j := by
  have hNpos : (0:ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      rw [h0,Nat.cast_zero,Real.log_zero] at hN
      have hpw : 1 ≤ b^200000 := one_le_pow₀ (by linarith only [hb])
      linarith only [hN,hpw]
    · exact_mod_cast h0
  have ha : 1 ≤ b^1220 := one_le_pow₀ (by linarith only [hb])
  have he : L+K+1 < log N := by
    linarith only [ha,hk,hl,hN,DG.power_room hb (by decide : 1220 < 200000)]
  have hu := exp_lt_exp.mpr he
  rw [exp_log hNpos,exp_add (L+K)] at hu
  have hh : (N:ℝ) ≤ 2*J.H j := by exact_mod_cast hhalf j
  linarith only [hu,hh,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (L+K)).le]

/-- The geometric statements of DD at both cutoffs for a box of dimension at
most `b^290` whose sides are all at least `N/2`, with `b^200000 ≤ log N`. -/
theorem geometry_long (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290)
    (hhalf : ∀ j, N ≤ 2*J.H j) (hl : b^200000 ≤ log N)
    (X : Line J.n d) (hd : (d:ℝ) ≤ b^290) :
    ∃ (U V : Submodule ℝ (Twin J.n d)) (l : ℕ),
      V ≤ U ∧ VerticalGenerators U (b^900) ∧ Short J X V (b^910) ∧
      Nonempty (Sections J X V (b^1240)) ∧ (l:ℝ) ≤ b^291 ∧
      Nonempty (Coordinates J X U l (b^300) (b^610)) := by
  obtain ⟨W,ω,hw,hh⟩ := packing J d X
  have hp : 1 ≤ b := by linarith only [hb]
  have hn := dimension_dim hb hJ hd
  have hc := initial hb hn hh
  obtain ⟨Y,hy,hY⟩ := hw.at_cutoff (K:=b^300) (L:=b^600) (by positivity)
    (price hb hn hc (by decide) (by decide))
    (long_edge_dim hb hhalf hl (pow_le_pow_right₀ hp (by decide))
      (pow_le_pow_right₀ hp (by decide)))
    (hn.trans (pow_le_pow_right₀ hp (by decide)))
  obtain ⟨Z,hz,hZ⟩ := hw.at_cutoff (K:=b^910) (L:=b^1220) (by positivity)
    (price hb hn hc (by decide) (by decide))
    (long_edge_dim hb hhalf hl (pow_le_pow_right₀ hp (by decide)) le_rfl)
    (hn.trans (pow_le_pow_right₀ hp (by decide)))
  refine ⟨plane Y (omitted ω (b^300)),plane Z (omitted ω (b^910)),J.n+d,
    ?_,hY.generators ?_,hZ.short,hZ.sections ?_,hn,hY.first_frame ?_⟩
  · rw [hz,hy]
    exact nested W ω (pow_le_pow_right₀ hp (by decide))
  · linarith only [one_le_pow₀ hp (n:=600),DG.power_room hb (by decide : 600 < 900)]
  · linarith only [one_le_pow₀ hp (n:=1220),DG.power_room hb (by decide : 1220 < 1240)]
  linarith only [one_le_pow₀ hp (n:=600),DG.power_room hb (by decide : 600 < 610)]

/-- The pairwise polar approximation of DD for a box of dimension at most
`b^290`. -/
theorem pair_long (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290)
    (G : Law d 1) (X : Line J.n d) (c : Vec d) (Z : Pt J.n → ℝ) (φ : Vec d → ℂ)
    (hd : (d:ℝ) ≤ b^290) (hz : Quadratic Z) (hφ : Amplitude φ (b^292))
    (hh : exp (-(b^291)) ≤ ‖cavg J.sites (fun y => reading φ G (X y+c) (Z y))‖)
    (P : Bi (Twin J.n d)) (hp : Polar G X Z P) :
    Entries J X P (b^300) (b^299) := by
  have hy : 1 ≤ b := by linarith only [hb]
  have hr : 100 ≤ b^292 := hb.trans (le_self_pow₀ hy (by decide))
  have ha : 100*b^292 ≤ b^300 := DG.power_room hb (by decide)
  have he : 101*b^292 ≤ b^299 := by
    linarith only [DG.power_room hb (by decide : 292 < 293),
      DG.power_room hb (by decide : 293 < 299),hr]
  have h₀ : exp (-(b^292)) ≤ ‖observed J φ G X c Z‖ :=
    (exp_monotone (neg_le_neg (pow_le_pow_right₀ hy (by decide : 291 ≤ 292)))).trans hh
  have hd' := hd.trans (pow_le_pow_right₀ hy (by decide : 290 ≤ 292))
  have hJ' := hJ.trans (pow_le_pow_right₀ hy (by decide : 290 ≤ 292))
  intro x y p r s t hs' ht h₁ h₂ hx hy'
  obtain ⟨a,hu⟩ := length_exists hr hs' (h₁.trans (exp_monotone (neg_le_neg ha)))
  obtain ⟨v,hv⟩ := length_exists hr ht (h₂.trans (exp_monotone (neg_le_neg ha)))
  rcases le_total a v with hl|hl
  · exact ordered_entry_dim hp hz hφ hr hd' hJ' h₀ he hs' ht hx hy' hu hv hl
  rw [hp.symm (lattice x p) (lattice y r)]
  simp_rw [mul_right_comm (exp (b^299)) s t]
  exact ordered_entry_dim hp hz hφ hr hd' hJ' h₀ he ht hs' hy' hx hv hu hl

/-- The DD factorization for a box of dimension at most `b^290` whose sides
are all at least `N/2`, with `b^200000 ≤ log N`: the statement of
`DD.Factorization` without `DI.Sample.Sides`. -/
theorem factorization_long (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290)
    (hhalf : ∀ j, N ≤ 2*J.H j) (hl : b^200000 ≤ log N)
    (G : Law d 1) (X : Line J.n d) (c : Vec d) (Z : Pt J.n → ℝ) (φ : Vec d → ℂ)
    (hh : (d:ℝ) ≤ b^290) (hg : LowLaw G (b^292)) (hz : Quadratic Z)
    (hφ : Amplitude φ (b^292))
    (hv : exp (-(b^291)) ≤ ‖cavg J.sites (fun y => reading φ G (X y+c) (Z y))‖) :
    Nonempty (Output J G X Z (b^1500)) := by
  obtain ⟨P,hp⟩ := has_polar G X hz
  obtain ⟨U,V,l,hle,hU,hV,⟨E'⟩,hdim,⟨E⟩⟩ := geometry_long hb hJ hhalf hl X hh
  have ht := pair_long hb hJ G X c Z φ hh hz hφ hv P hp
  obtain ⟨hc,hfit⟩ := fit_price hb hdim
  have hx : (l:ℝ) ≤ b^610 :=
    hdim.trans (pow_le_pow_right₀ (by linarith only [hb]) (by decide))
  obtain ⟨F,q,ha⟩ := E.assemble ht hp.symm hx hc hfit
  have he : 1 ≤ b := by linarith only [hb]
  have hx' : b ≤ b^900 := le_self_pow₀ he (by decide)
  have hw : b^900 ≤ b^1240 := pow_le_pow_right₀ he (by decide)
  have h₁ : 3*b^900+2 ≤ b^910 := by
    linarith only [DG.power_room hb (by decide : 900 < 910),hx',hb]
  have h₂ : b^900+(b^1240+b^1240)+1 ≤ b^1500 := by
    linarith only [DG.power_room hb (by decide : 1240 < 1500),hx',hb,hw]
  have hr := ha.restrict hp (low_raise hg (pow_le_pow_right₀ he (by decide))) hU hV hle h₁
  exact E'.factor hr ha.symm ha.integer ha.pos ha.cost hz (pow_le_pow_right₀ he (by decide))
    h₂ (ha.slow hp E' hle (by positivity) (by linarith only [h₂]))

end DD
end FourTerm
