module

public import FourTermBound.DVParts
public import FourTermBound.DVAffine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Box
variable (I : Box) (S : Fin I.n → Prop)

def embed : Pt (I.part S).n →+ Pt I.n where
  toFun x := I.glue S x 0
  map_zero' := by
    ext i
    by_cases h : S i <;> simp [glue, h]; rfl
  map_add' x y := by
    ext i
    by_cases h : S i <;> simp [glue, h]; rfl

lemma reassemble (x : Pt (I.part S).n) (y : Pt (I.other S).n) :
    I.glue S 0 y + I.embed S x = I.glue S x y := by
  ext i
  by_cases h : S i <;> simp [embed, glue, h]; rfl

def slice (y : Pt (I.other S).n) (hy : y ∈ (I.other S).sites) : Cut (I.part S) I where
  base := I.glue S 0 y
  lin := I.embed S
  into x hx := by rw [reassemble]; exact I.glue_mem S hx hy
  inj := by
    intro x _ x' _ e
    simp only [reassemble] at e
    simpa only [glue_left] using congrArg (I.extract S) e

lemma slice_at (y : Pt (I.other S).n) (hy : y ∈ (I.other S).sites)
    (x : Pt (I.part S).n) : (I.slice S y hy).atPt x = I.glue S x y :=
  I.reassemble S x y

theorem part_card : ↑I.sites.card =
    ((I.other S).sites.card : ℝ) * ((I.part S).sites.card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    (I.sum_glue S (fun _ => (1:ℝ))).symm

theorem part_volume : I.volume = (I.other S).volume + (I.part S).volume := by
  unfold volume
  rw [I.part_card S, Real.log_mul (by exact_mod_cast (I.other S).card_pos.ne')
    (by exact_mod_cast (I.part S).card_pos.ne')]

theorem volume_sum : I.volume = ∑ i, log (I.H i : ℝ) := by
  unfold volume
  rw [card,Nat.cast_prod,Real.log_prod]
  exact fun i _ => by exact_mod_cast (I.pos i).ne'

theorem dim_of_volume (h : 0 < I.volume) : 0 < I.n := by
  by_contra! hh
  have hn : I.n = 0 := Nat.eq_zero_of_le_zero hh
  have : IsEmpty (Fin I.n) := by rw [hn]; infer_instance
  simp [volume_sum] at h

theorem volume_bounded {L : ℝ} (h : ∀ i, log (I.H i : ℝ) ≤ L) :
    I.volume ≤ I.n * L := by
  rw [volume_sum]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

def keep (L : ℝ) (i : Fin I.n) : Prop := L ≤ log (I.H i)

theorem keep_long (L : ℝ) : (I.part (I.keep L)).Long L :=
  fun j => (I.idx (I.keep L) j).property

theorem keep_volume (L : ℝ) (hL : 0 ≤ L) :
    I.volume - I.n * L ≤ (I.part (I.keep L)).volume := by
  rw [I.part_volume (I.keep L)]
  have h : (I.other (I.keep L)).volume ≤ I.n * L := by
    apply le_trans ((I.other (I.keep L)).volume_bounded _)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (I.part_n (fun i => ¬ I.keep L i))) hL)
    intro j
    exact le_of_not_ge (I.idx (fun i => ¬ I.keep L i) j).property
  linarith only [h]

/-- A fiber has average at least as large as the overall average. -/
theorem freeze (f : Pt I.n → ℝ) (a : ℝ) (hs : a * I.sites.card < ∑ x ∈ I.sites, f x) :
    ∃ u : Cut (I.part S) I,
      a * (I.part S).sites.card < ∑ x ∈ (I.part S).sites, f (u.atPt x) := by
  rw [I.part_card S, ← I.sum_glue S f] at hs
  by_contra! h
  apply (not_le_of_gt hs)
  calc
    _ ≤ ∑ _y ∈ (I.other S).sites, a * ((I.part S).sites.card : ℝ) := by
      refine sum_le_sum fun y hy => ?_
      simpa only [slice_at] using h (I.slice S y hy)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Box

variable {I L : Box} {d : ℕ}

def pullList (C : Fin d → Quad I.n) (u : Cut L I) : Fin d → Quad L.n :=
  fun i => (C i).pull u

@[simp] theorem near_pull (C : Fin d → Quad I.n) (u : Cut L I) (x : Pt L.n) (w : ℝ) :
    Near (pullList C u) x w ↔ Near C (u.atPt x) w := by
  simp only [Near, pullList, Quad.pull_eval]

theorem reward_pull (f : Pt I.n → ℝ) (C : Fin d → Quad I.n) (u : Cut L I)
    (w v g : ℝ) (x : Pt L.n) :
    reward (f ∘ u.atPt) (pullList C u) w v g x = reward f C w v g (u.atPt x) := by
  simp only [reward, Function.comp_apply, near_pull]

theorem Score.freeze {f : Pt I.n → ℝ} {C : Fin d → Quad I.n} {w v g : ℝ}
    (h : Score I f C w v g) (S : Fin I.n → Prop) :
    ∃ u : Cut (I.part S) I, Score (I.part S) (f ∘ u.atPt) (pullList C u) w v g := by
  obtain ⟨u,hu⟩ := I.freeze S (reward f C w v g) 0 (by rw [zero_mul]; exact h)
  exact ⟨u,by simpa only [Score, reward_pull, zero_mul] using hu⟩

end FourTerm
