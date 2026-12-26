module

public import FourTermBound.DVDHInitial

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Signal.Selection
variable {g : Orbit n A.d A.k} {P : DI.Sample.Path n J.n}
  {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
  {Φ : Finset (Vec n)} {θ : Pt J.n → Vec t}
  {H₁ : AddSubgroup (Vec A.k)}
  {W : Signal.Coordinates A.F H₁ J.sites b (firstCost b) (exp (-b)) t}
  {u : Pt t}

variable {R : Rule (DI.Sample.Path n J.n)}
  {T : OptionSet A J.n → DG.Series n}

open Signal DJ
def null_direction (G : Law d k) (H : AddSubgroup (Vec k)) : Insertion G H 0 where
  J := 0
  isotropic := by simp [Law.cross_zero]

def direct_coords (hb : 100 ≤ b) (hf : Data A.F b) (H : AddSubgroup (Vec A.k))
    (g : Orbit n A.d A.k) (P : DI.Sample.Path n J.n) :
    Coordinates A.F H J.sites b (firstCost b) (exp (-b)) 0 where
  big := hb
  high := le_self_pow₀ (by linarith only [hb]) (by decide)
  floor := by
    rw [exp_le_exp]
    have h : b ≤ firstCost b := le_self_pow₀ (by linarith only [hb]) (by decide)
    linarith only [hb,h]
  dim := by rw [Nat.cast_zero]; unfold firstCost; positivity
  data := hf
  q := 1
  positive := Nat.zero_lt_one
  e := 0
  g y := pointAt g (site P y)
  U := 0
  V := 0
  direction _ := null_direction _ _
  small _ _ := by simp [Bounded]; intro _; positivity
  size _ _ := by
    intro x l hl _
    simp only [null_direction,LinearMap.zero_apply,Prod.fst_zero,Prod.snd_zero]
    constructor <;> intro _ <;> simp only [Pi.zero_apply,abs_zero] <;> positivity
  periods _ _ := fun _ => ⟨0,0,by ext <;> simp [null_direction,DQ.times,asReal]⟩
  commute _ _ := by
    intro u
    simp only [null_direction,LinearMap.zero_apply,Prod.fst_zero]
    rw [cross_reverse,Law.cross_zero,neg_zero]
    exact H.zero_mem

theorem initial_direct (hb : 100 ≤ b) (hf : Data A.F b)
    (hs : exp (-b) ≤ carried A g (whole J) w P) :
    initial (t:=0) J b (firstCost b) A w g 0 P := by
  let g₀ := pull g P
  let D := decomposition hb hf
  let H := hidden D J.sites (w ∘ site P) g₀.X g₀.Z
  let W := direct_coords (J:=J) hb hf H g P
  refine ⟨g₀,D,W,0,hs,?_,fun j => j.elim0,?_⟩
  · refine ⟨⟨still J.n (0,0),fun _ => rfl⟩,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
    · intro y _
      constructor <;> intro _ <;> simp [W,direct_coords] <;> positivity
    · change ((1:ℕ):ℝ) ≤ exp (firstCost b)
      rw [Nat.cast_one]
      exact one_le_exp (by unfold firstCost; positivity)
    intro _ _ _ _
    simp [Smoothing.Matches,W,direct_coords]
  intro i _
  have he : W.test.formula i 0 = pointAt g (site P i) := by
    ext <;> simp [W,direct_coords,Coordinates.test,Coordinates.right,
      Insertion.place,null_direction,Law.prod,Law.cross,DQ.pair,DQ.frac]
  rw [Pi.zero_apply,he]
  exact same _ _ _

theorem initial_constant (hb : 100 ≤ b) (hf : Data A.F b)
    (hf' : ∀ x z, A.F.F x z = A.F.F 0 0)
    (hp : exp (-b) ≤ R.prob (observed J w b A)) :
    ∃ g : Orbit n A.d A.k, exp (-(firstCost b)) ≤
      R.prob (initial (t:=0) J b (firstCost b) A w g 0) := by
  have ht : b ≤ firstCost b := le_self_pow₀ (by linarith only [hb]) (by decide)
  refine ⟨still n (0,0),(exp_monotone (neg_le_neg ht)).trans (hp.trans (Rule.prob_mono ?_))⟩
  intro P _ hs
  obtain ⟨g,hg⟩ := hs
  apply initial_direct hb hf
  rw [carried,whole_support]
  refine hg.trans_eq (avg.congr ?_)
  intro i _
  exact congrArg (fun t => w (site P i) * t) (hf' _ _)

end DH
end FourTerm
