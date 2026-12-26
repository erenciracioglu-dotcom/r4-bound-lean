module

public import FourTermBound.DVDFTransfer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}

variable {t t' : Pt J.n} {X Y : Pt I.n} {E : Pt I.n → ℝ}


/-- Conditions on a zero-extended residual in DF §3. A tag labels a
physical cell. Congruences are imposed on the full site vector. -/
structure Residual (I : Box) (b : ℝ) (tag : Pt I.n → Pt I.n) (E : Pt I.n → ℝ) : Prop where
  off : Off I.sites E
  norm : energy I.sites E ≤ 10
  close : ∀ X ∈ I.sites, ∀ Y ∈ I.sites, tag X = tag Y → Close I b X Y
  cancel : ∀ d : ℕ, 0 < d → d ≤ level (100*b) → ∀ X ∈ I.sites,
    |avg (I.sites.filter fun Y => (tag Y,rems d Y) = (tag X,rems d X)) E| ≤ exp (-(50*b))

variable {tag : Pt I.n → Pt I.n}

lemma Residual.pair (h : Residual I b tag E) (hs : Settings I J N U₀ S b) (hb : 100 ≤ b)
    (hg : Good N b A (t'-t)) (ht : t ∈ S.support) (ht' : t' ∈ S.support) :
    pairing I.sites E (choices J.n U₀) (t'-t) ≤ 71*exp (-(50*b)) := by
  have hp := (exp_pos _).trans_le (wide_parameters hs hb)
  have hn : 0 < N := by exact_mod_cast hp
  have hz : A.get (t'-t) ∈ DG.square N :=
    projected_diff hs A _ (get_in A ht') _ (get_in A ht)
  refine at_ten h.norm (exp_pos _).le (edge_bound hs hb) ?_
  apply h.off.class_bound ⟨_,I.origin⟩ inside
    (fun Y => (tag Y,rems (divisor A (t'-t)) Y)) (exp_pos _).le
    (h.cancel _ (hg.positive hn) hg.2)
  intro X hx Y hy he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  exact hg.transport hs hb hz (h.close X hx Y hy he₁) ((matches_iff _ _ _).mpr he₂)

lemma Residual.one (h : Residual I b tag E) (hs : Settings I J N U₀ S b) (hb : 100 ≤ b)
    (A : Axes J.n) (ht' : t' ∈ S.support) :
    avg S.support (fun t => pairing I.sites E (choices J.n U₀) (t'-t)) ≤
      81*exp (-(50*b)) := by
  have he (t) (ht : t ∈ S.support) : pairing I.sites E (choices J.n U₀) (t'-t) ≤
      71*exp (-(50*b))+10*(if ¬ Good N b A (t'-t) then 1 else 0) := by
    by_cases hh : Good N b A (t'-t)
    · simpa [hh] using h.pair hs hb hh ht ht'
    have hu := h.off.pair_bound (R:=choices J.n U₀) ⟨_,stopped _ _⟩ (t'-t)
    rw [ite_eq_left hh]
    linarith only [hu,h.norm,exp_pos (-(50*b))]
  apply (avg.mono he).trans
  rw [avg.add,avg.const S.present,avg.mul]
  linarith only [rare hs hb A t' ht']

theorem Residual.second (h : Residual I b tag E) (hs : Settings I J N U₀ S b) (hb : 100 ≤ b) :
    (rule I J.n U₀).apply (fun P => (sampled E S.support P)^2) ≤ exp (-(40*b)) := by
  obtain ⟨A⟩ := good_axes hs.dim
  apply (Paths.second h.off U₀ S.support).trans
  rw [avg.commute]
  apply (avg.bound S.present (fun _ ht => h.one hs hb A ht)).trans
  apply (mul_le_mul_of_nonneg_right (show 81 ≤ exp (10*b) by
    linarith only [hb,add_one_le_exp (10*b)]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

end DF.Paths
end FourTerm
