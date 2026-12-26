module

public import FourTermBound.DVRowBudget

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

open Signal.Selection
variable {L B : ℝ} {S₀ : DK.Frame A.k} {K₀ : Vec A.d →ₗ[ℝ] Vec A.d}
  {Y : Pt n → Vec A.k} {X : Line n A.d}
  {P : DI.Sample.Path n J.n} {R : Rule (DI.Sample.Path n J.n)}


def full (k : ℕ) : DK.Frame k := ⟨1,by simp,∅⟩

lemma full_row (i : Fin k) (v : Vec k) : rowValue ((full k).M i) v = v i := by
  simp [rowValue,full,Matrix.one_apply]

lemma full_zero {v : Vec k} (hv : (full k).space.mem v) : v = 0 := by
  funext i
  exact (full_row i v).symm.trans (((full k).mem v).mp hv i (by simp [full]))

lemma fixed_direct (g : Orbit n d k) (hl : (k:ℝ) ≤ L) :
    FixedRows F L (direction g) (full k) (fun y => (principal g y).2) 0 := by
  have h (v : Vec d) : F.G.cross 0 v = 0 := by rw [Signal.cross_reverse,Law.cross_zero,neg_zero]
  refine ⟨hl,DK.Frame.start_good ((Nat.cast_nonneg _).trans hl),
    Pure.of_principal g,?_,?_,?_⟩
  · refine ⟨fun p => ⟨0,by simp [asReal_zero]⟩,fun _ t ht _ i => ?_⟩
    simp only [LinearMap.zero_apply,Pi.zero_apply,abs_zero]
    positivity
  · intro u v
    rw [LinearMap.zero_apply,h]
    intro i
    simp [rowValue]
  intro u x
  rw [LinearMap.zero_apply,h]
  intro i
  simp [rowValue]

lemma pure_zero : Pure (n:=n) (d:=d) 0 :=
  ⟨fun _ => Quadratic.const 0,rfl,fun _ => rfl⟩

lemma rows_direct (g : Orbit n A.d A.k) (hb : 100 ≤ b) (hf : Data A.F b) (hL : 0 ≤ L)
    (hs : exp (-b) ≤ carried A g (whole J) w P) :
    hasRows J b L A w (direction g) (full A.k) (fun y => (principal g y).2) 0 P := by
  let D := Signal.decomposition hb hf
  refine ⟨pull g P,D,hs,⟨⟨0,0,0,0,0,pure_zero,pure_zero,?_,1,Nat.zero_lt_one,
    by rw [Nat.cast_one]; exact one_le_exp hL,Fractions.zero 1,Fractions.zero 1,?_,?_,?_⟩⟩⟩
  · intro _ _
    constructor <;> intro _ <;> simp <;> positivity
  · intro z hz
    rw [full_zero hz]
    exact AddSubgroup.zero_mem _
  · intro y
    simp only [remaining,AddMonoidHom.zero_apply,AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,LinearMap.zero_apply,
      zero_add,add_zero]
    exact congrArg Prod.fst (principal.pull g P y)
  intro y i _
  simp [full_row,principal.pull,correction,Law.cross]

end DH
end FourTerm
