module

public import FourTermBound.DVProgression

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Dyadic

def Unit (x : ℝ) := 0 ≤ x ∧ x < 1

def bins (ε : ℝ) := ⌈1/ε⌉₊

def bin (ε x : ℝ) : ℕ := ⌊x/ε⌋₊

lemma bin_lt {x ε : ℝ} (hε : 0 < ε) (hx : Unit x) : bin ε x < bins ε := by
  have h : x/ε < 1/ε := div_lt_div_of_pos_right hx.2 hε
  exact (Nat.floor_lt (div_nonneg hx.1 hε.le)).mpr (h.trans_le (Nat.le_ceil _))

lemma bin_close {x y ε : ℝ} (hε : 0 < ε) (hx : Unit x) (hy : Unit y)
    (h : bin ε x = bin ε y) : |x-y| ≤ ε := by
  have u : (bin ε x:ℝ)*ε ≤ x :=
    (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hx.1 hε.le))
  have v : (bin ε y:ℝ)*ε ≤ y :=
    (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hy.1 hε.le))
  have s : x < ((bin ε x:ℝ)+1)*ε := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  have t : y < ((bin ε y:ℝ)+1)*ε := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  rw [h] at u s
  rw [abs_le]
  constructor <;> linarith

variable {D : ℕ} {ε : ℝ}

def labels (N D : ℕ) := Fintype.piFinset fun _i : Fin D => range N

lemma labels_size (N D : ℕ) : (labels N D).card = N^D := by
  simp [labels,Fintype.card_piFinset]

theorem cluster {S : Finset (Pt D)} (h : S.Nonempty) (f : Fin D → Pt D →+ ℝ)
    (hf : ∀ x ∈ S, ∀ i, Unit (f i x)) (hε : 0 < ε) :
    ∃ T : Finset (Pt D), S.card ≤ bins ε ^ D * T.card ∧
      ∀ i, ∀ x ∈ T, ∀ y ∈ T, |f i x - f i y| ≤ ε := by
  let key (x : Pt D) := fun i => bin ε (f i x)
  have sub : S.image key ⊆ labels (bins ε) D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [labels,Fintype.mem_piFinset]
    exact fun i => mem_range.mpr (bin_lt hε (hf x hx i))
  obtain ⟨z,_,hz⟩ := largest_fiber h key
  refine ⟨_,hz.trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans (labels_size _ _).le)),?_⟩
  intro i x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact bin_close hε (hf x hx i) (hf y hy i) (congrFun (hx'.trans hy'.symm) i)

theorem lattice {S : Finset (Pt D)} (h : S.Nonempty) (f : Fin D → Pt D →+ ℝ)
    (hf : ∀ x ∈ S, ∀ i, Unit (f i x)) (hε : 0 < ε) :
    ∃ (J : Box) (L : Pt J.n →+ Pt D), J.n ≤ D ∧ Function.Injective L ∧
      S.card ≤ (bins ε * (2*(D+1)))^D * J.sites.card ∧
      ∀ u ∈ J.sites, ∀ i, |f i (L u)| ≤ ε := by
  obtain ⟨T,hm,ht⟩ := cluster h f hf hε
  obtain ⟨B,q,hb⟩ := extract T
  refine ⟨sizes B q, embed B, hb.free.size, hb.free.inj,?_ ,?_⟩
  · rw [mul_pow,mul_assoc]
    exact hm.trans (Nat.mul_le_mul_left _ hb.many)
  · exact fun _ hu i => hb.test hε.le (ht i) hu

lemma bins_upper (hε : 0 < ε) (h : ε ≤ 1) : (bins ε:ℝ) ≤ 2/ε := by
  apply (Nat.ceil_lt_add_one (show 0 ≤ 1/ε by positivity)).le.trans
  field_simp
  linarith only [h]

lemma lattice_cost {I J : Box} (hε : 0 < ε) (h : ε ≤ 1)
    (hc : I.sites.card ≤ (bins ε * (2*(D+1)))^D * J.sites.card) :
    I.volume - D * log (4*((D:ℝ)+1)/ε) ≤ J.volume := by
  have hi : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos
  have hj : 0 < (J.sites.card:ℝ) := by exact_mod_cast J.card_pos
  have hb : (bins ε:ℝ)*(2*((D:ℝ)+1)) ≤ 4*((D:ℝ)+1)/ε := by
    apply le_trans (mul_le_mul_of_nonneg_right (bins_upper hε h) (by positivity))
    rw [div_mul_eq_mul_div]
    exact le_of_eq (by ring)
  have ha : (I.sites.card:ℝ) ≤ (4*((D:ℝ)+1)/ε)^D * J.sites.card := by
    have k := Nat.cast_le (α:=ℝ) |>.mpr hc
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at k
    exact k.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb D) hj.le)
  have ht := log_le_log hi ha
  rw [log_mul (by positivity) hj.ne',log_pow] at ht
  unfold Box.volume
  linarith only [ht]

end Dyadic
end FourTerm
