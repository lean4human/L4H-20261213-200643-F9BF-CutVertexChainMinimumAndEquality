-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.Graph.CutVertexChains.Conjecture1

open SimpleGraph
open D5.S3.Combinatorics.Graph.CutVertexChains
open D5.S3.Combinatorics.Graph.CutVertexChains.Implementation
open D5.S3.Combinatorics.Graph.UnicyclicMinimization

private def endRootEdge (p : ℕ) (i : Fin p) : Prop :=
  p ≤ 2 ∨ i.val = 0 ∨ i.val + 1 = p

private def endInnerEdge (p : ℕ) (i j : Fin p) : Prop :=
  3 ≤ p ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

private def singleEndEquiv : Fin 1 ≃ PUnit.{1} := Equiv.ofUnique (Fin 1) PUnit.{1}

private def endEquiv : (p : ℕ) → Option (Fin p) ≃ GadgetVertex p
  | 0 => by
    change Option (Fin 0) ≃ PUnit.{1}
    exact Equiv.ofUnique _ _
  | 1 => Equiv.optionCongr singleEndEquiv
  | 2 => Equiv.optionCongr finTwoEquiv
  | n + 3 => (finSuccEquiv (n + 3)).symm

private theorem endEquiv_none (p : ℕ) : endEquiv p none = gadgetRoot p := by
  obtain _ | _ | _ | n := p
  · rfl
  · rfl
  · rfl
  · exact finSuccEquiv_symm_none

private theorem cycleEdgeArithmetic {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        a.val = 0 ∧ b.val + 1 = n ∨ b.val = 0 ∧ a.val + 1 = n := by
  have subOne (x y : Fin n) : (x - y).val = 1 ↔
      (x.val : ℤ) - y.val + (↑(if y ≤ x then (0 : ℕ) else n) : ℤ) = 1 := by
    rw [← Fin.intCast_val_sub_eq_sub_add_ite]
    norm_cast
  rw [cycleGraph_adj', subOne, subOne]
  split_ifs <;> simp only [Fin.le_def, Nat.cast_zero] at * <;> omega

private theorem forkAdj (x y : Option Bool) :
    (forkGlue.graph edge edge).Adj x y ↔
      (x = none ∧ y ≠ none) ∨ (y = none ∧ x ≠ none) := by
  have hl (v : Option PUnit.{1}) : forkGlue.left v = v.map (fun _ => false) := rfl
  have hr (v : Option PUnit.{1}) : forkGlue.right v = v.map (fun _ => true) := rfl
  cases x <;> cases y <;>
    simp [OnePoint.graph, SimpleGraph.map_adj, hl, hr, Implementation.edge, Score.addLeaf,
      Option.exists]

private theorem endRootAdj (p : ℕ) (i : Fin p) :
    (gadget p).Adj (gadgetRoot p) (endEquiv p (some i)) ↔ endRootEdge p i := by
  obtain _ | _ | _ | n := p
  · exact i.elim0
  · change (Score.addLeaf (⊥ : SimpleGraph PUnit.{1}) (PUnit.unit : PUnit.{1})).Adj none
        (some (singleEndEquiv i)) ↔ _
    simp [Score.addLeaf, endRootEdge]
  · change (forkGlue.graph edge edge).Adj none (some (finTwoEquiv i)) ↔ _
    simp [forkAdj, endRootEdge]
  · change (cycleGraph (n + 4)).Adj 0 ((finSuccEquiv (n + 3)).symm (some i)) ↔ _
    rw [finSuccEquiv_symm_some, cycleEdgeArithmetic (by omega)]
    change (0 + 1 = i.val + 1 ∨ (i.val + 1) + 1 = 0 ∨
      (0 : ℕ) = 0 ∧ (i.val + 1) + 1 = n + 4 ∨ i.val + 1 = 0 ∧ (0 : ℕ) + 1 = n + 4) ↔
      n + 3 ≤ 2 ∨ i.val = 0 ∨ i.val + 1 = n + 3
    omega

private theorem endInnerAdj (p : ℕ) (i j : Fin p) :
    (gadget p).Adj (endEquiv p (some i)) (endEquiv p (some j)) ↔ endInnerEdge p i j := by
  obtain _ | _ | _ | n := p
  · exact i.elim0
  · change (Score.addLeaf (⊥ : SimpleGraph PUnit.{1}) (PUnit.unit : PUnit.{1})).Adj
        (some (singleEndEquiv i)) (some (singleEndEquiv j)) ↔ _
    simp [Score.addLeaf, endInnerEdge]
  · change (forkGlue.graph edge edge).Adj (some (finTwoEquiv i)) (some (finTwoEquiv j)) ↔ _
    simp [forkAdj, endInnerEdge]
  · change (cycleGraph (n + 4)).Adj ((finSuccEquiv (n + 3)).symm (some i))
        ((finSuccEquiv (n + 3)).symm (some j)) ↔ _
    simp only [finSuccEquiv_symm_some, cycleEdgeArithmetic (by omega : 3 ≤ n + 4),
      Fin.val_succ, endInnerEdge]
    omega

private abbrev ArmVertex (p l : ℕ) := Fin (l + 1) ⊕ Fin p

private def armEncode (p : ℕ) : (l : ℕ) → ArmVertex p l → GadgetPathVertex p l
  | 0, .inl _ => endEquiv p none
  | 0, .inr i => endEquiv p (some i)
  | l + 1, .inl i => Fin.lastCases none (fun j => some (armEncode p l (.inl j))) i
  | l + 1, .inr i => some (armEncode p l (.inr i))

private theorem armEncode_last (p l : ℕ) :
    armEncode p l (.inl (Fin.last l)) = gadgetPathRoot p l := by
  cases l with
  | zero => exact endEquiv_none p
  | succ l => simp [armEncode, gadgetPathRoot, Score.tip]

private theorem armEncode_bijective (p l : ℕ) : Function.Bijective (armEncode p l) := by
  induction l with
  | zero =>
    constructor
    · rintro (i | i) (j | j) h
      · congr 1
        exact (Fin.eq_zero i).trans (Fin.eq_zero j).symm
      · have he : (none : Option (Fin p)) = some j := (endEquiv p).injective h
        simp at he
      · have he : (some i : Option (Fin p)) = none := (endEquiv p).injective h
        simp at he
      · have h' := Option.some.inj ((endEquiv p).injective h)
        rw [h']
    · intro x
      generalize he : (endEquiv p).symm x = v
      cases v with
      | none => exact ⟨.inl 0, by simpa [armEncode] using congrArg (endEquiv p) he.symm⟩
      | some i => exact ⟨.inr i, by simpa [armEncode] using congrArg (endEquiv p) he.symm⟩
  | succ l ih =>
    constructor
    · rintro (i | i) (j | j)
      · refine Fin.lastCases ?_ (fun i => ?_) i <;>
          refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [armEncode]
        intro h
        simpa using ih.1 (a₁ := .inl i) (a₂ := .inl j) h
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [armEncode]
        intro h
        simpa using ih.1 (a₁ := .inl i) (a₂ := .inr j) h
      · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [armEncode]
        intro h
        simpa using ih.1 (a₁ := .inr i) (a₂ := .inl j) h
      · simp [armEncode]
        intro h
        simpa using ih.1 (a₁ := .inr i) (a₂ := .inr j) h
    · rintro (_ | x)
      · exact ⟨.inl (Fin.last (l + 1)), by simp [armEncode]⟩
      · obtain ⟨a | a, ha⟩ := ih.2 x
        · exact ⟨.inl a.castSucc, by simpa [armEncode] using congrArg some ha⟩
        · exact ⟨.inr a, by simpa [armEncode] using congrArg some ha⟩

private def armAdj (p l : ℕ) : ArmVertex p l → ArmVertex p l → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr j => i.val = 0 ∧ endRootEdge p j
  | .inr i, .inl j => j.val = 0 ∧ endRootEdge p i
  | .inr i, .inr j => endInnerEdge p i j

private theorem arm_tip_iff (p l : ℕ) (x : ArmVertex p l) :
    armEncode p l x = gadgetPathRoot p l ↔ x = .inl (Fin.last l) := by
  rw [← armEncode_last]
  exact (armEncode_bijective p l).1.eq_iff

private theorem armAdj_encode (p l : ℕ) (x y : ArmVertex p l) :
    (gadgetPath p l).Adj (armEncode p l x) (armEncode p l y) ↔ armAdj p l x y := by
  induction l with
  | zero =>
    have hz (i : Fin 1) : i.val = 0 := Fin.val_eq_zero i
    rcases x with i | i <;> rcases y with j | j
    · simp [gadgetPath, Score.extendPath, armEncode, armAdj]
    · simpa [gadgetPath, Score.extendPath, armEncode, endEquiv_none, armAdj, hz] using endRootAdj p j
    · simpa [gadgetPath, Score.extendPath, armEncode, endEquiv_none, armAdj, hz, adj_comm] using endRootAdj p i
    · simpa [gadgetPath, Score.extendPath, armEncode, armAdj] using endInnerAdj p i j
  | succ l ih =>
    rcases x with i | i <;> rcases y with j | j
    · refine Fin.lastCases ?_ (fun i => ?_) i <;>
        refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, armAdj, Fin.val_last]
      · simp only [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, Fin.lastCases_last,
          Fin.lastCases_castSucc, armAdj, Fin.val_last, Fin.val_castSucc]
        change armEncode p l (.inl j) = gadgetPathRoot p l ↔ _
        rw [arm_tip_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
        omega
      · simp only [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, Fin.lastCases_last,
          Fin.lastCases_castSucc, armAdj, Fin.val_last, Fin.val_castSucc]
        change armEncode p l (.inl i) = gadgetPathRoot p l ↔ _
        rw [arm_tip_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
        omega
      · simpa [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, armAdj] using ih (.inl i) (.inl j)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, Fin.lastCases_last,
          armAdj, Fin.val_last]
        change armEncode p l (.inr j) = gadgetPathRoot p l ↔ _
        rw [arm_tip_iff]
        simp
      · simpa [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, armAdj] using ih (.inl i) (.inr j)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, Fin.lastCases_last,
          armAdj, Fin.val_last]
        change armEncode p l (.inr i) = gadgetPathRoot p l ↔ _
        rw [arm_tip_iff]
        simp
      · simpa [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, armAdj] using ih (.inr i) (.inl j)
    · simpa [gadgetPath, Score.extendPath, Score.addLeaf, armEncode, armAdj] using ih (.inr i) (.inr j)

private def endExtra (p : ℕ) (i : Fin p) : {v : GadgetVertex p // v ≠ gadgetRoot p} :=
  ⟨endEquiv p (some i), fun h => by
    rw [← endEquiv_none p] at h
    exact Option.some_ne_none _ ((endEquiv p).injective h)⟩

private noncomputable def endExtraEquiv (p : ℕ) :
    Fin p ≃ {v : GadgetVertex p // v ≠ gadgetRoot p} :=
  Equiv.ofBijective (endExtra p) ⟨fun _ _ h =>
    Option.some.inj ((endEquiv p).injective (congrArg Subtype.val h)), fun x => by
    generalize h : (endEquiv p).symm x.val = v
    have hv : x.val = endEquiv p v := by
      rw [← h, Equiv.apply_symm_apply]
    cases v with
    | none => exact False.elim (x.property (hv.trans (endEquiv_none p)))
    | some i => exact ⟨i, Subtype.ext hv.symm⟩⟩

private noncomputable def chainEquiv (p l q : ℕ) : CutChainVertex p l q ≃ ChainVertex p l q :=
  (Equiv.sumAssoc (Fin (l + 1)) (Fin p) (Fin q)).symm.trans
    (Equiv.sumCongr (Equiv.ofBijective (armEncode p l) (armEncode_bijective p l)) (endExtraEquiv q))

private theorem gluedLeftLeft {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (x y : A) :
    ((joinAt a b).graph G H).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  change (G.map (joinAt a b).left).Adj _ _ ∨ (H.map (joinAt a b).right).Adj _ _ ↔ _
  constructor
  · rintro (h | h)
    · exact (SimpleGraph.map_adj_apply (f := (joinAt a b).left)).mp h
    · obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      have hu' := ((joinAt a b).identify x u).mp hu.symm
      have hv' := ((joinAt a b).identify y v).mp hv.symm
      exact False.elim (huv.ne (hu'.2.trans hv'.2.symm))
  · intro h
    exact Or.inl ((SimpleGraph.map_adj_apply (f := (joinAt a b).left)).mpr h)

private theorem joinedRight {A B : Type*} (a : A) (b : B) (v : {v : B // v ≠ b}) :
    (joinAt a b).right v.val = .inr v := by
  classical
  simp [joinAt, v.property]

private theorem gluedLeftRight {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (x : A) (y : {v : B // v ≠ b}) :
    ((joinAt a b).graph G H).Adj (.inl x) (.inr y) ↔ x = a ∧ H.Adj b y.val := by
  change (G.map (joinAt a b).left).Adj _ _ ∨ (H.map (joinAt a b).right).Adj _ _ ↔ _
  constructor
  · rintro (h | h)
    · obtain ⟨_, v, _, _, hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      change Sum.inl v = Sum.inr y at hv
      cases hv
    · rw [← joinedRight a b y] at h
      obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      have ⟨hxa, hub⟩ := ((joinAt a b).identify x u).mp hu.symm
      change x = a at hxa
      change u = b at hub
      have hvy : v = y.val := (joinAt a b).right.injective hv
      exact ⟨hxa, by simpa [hub, hvy] using huv⟩
  · rintro ⟨hx, h⟩
    subst x
    right
    change (H.map (joinAt a b).right).Adj ((joinAt a b).left (joinAt a b).a) (Sum.inr y)
    rw [← joinedRight a b y, (joinAt a b).root_eq]
    exact SimpleGraph.map_adj_apply.mpr h

private theorem gluedRightRight {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (x y : {v : B // v ≠ b}) :
    ((joinAt a b).graph G H).Adj (.inr x) (.inr y) ↔ H.Adj x.val y.val := by
  change (G.map (joinAt a b).left).Adj _ _ ∨ (H.map (joinAt a b).right).Adj _ _ ↔ _
  rw [← joinedRight a b x, ← joinedRight a b y, SimpleGraph.map_adj_apply]
  constructor
  · rintro (h | h)
    · obtain ⟨_, _, _, hu, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      exact False.elim (x.property (((joinAt a b).identify _ _).mp hu).2)
    · exact h
  · exact Or.inr

private theorem spine_ne_of_adj {l : ℕ} (i j : Fin (l+1))
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : i ≠ j := by
  rintro rfl
  omega

private theorem end_ne_of_adj {p : ℕ} (i j : Fin p)
    (h : endInnerEdge p i j) : i ≠ j := by
  rintro rfl
  unfold endInnerEdge at h
  omega

private noncomputable def chainBridge (p l q : ℕ) : cutChainGraph p l q ≃g chain p l q where
  toEquiv := chainEquiv p l q
  map_rel_iff' := by
    intro x y
    rcases x with a | (a | a) <;> rcases y with b | (b | b) <;> simp only [cutChainGraph, fromRel_adj, cutChainArc]
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inl a)) (chainEquiv p l q (.inl b)) ↔
          armAdj p l (.inl a) (.inl b) from
          (gluedLeftLeft _ _ _ _ _ _).trans (armAdj_encode _ _ _ _)]
      simp only [armAdj, ne_eq, Sum.inl.injEq]
      exact ⟨fun h => ⟨spine_ne_of_adj a b h, h⟩, And.right⟩
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inl a)) (chainEquiv p l q (.inr (.inl b))) ↔
          armAdj p l (.inl a) (.inr b) from
          (gluedLeftLeft _ _ _ _ _ _).trans (armAdj_encode _ _ _ _)]
      simp [armAdj, endRootEdge]
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inl a)) (chainEquiv p l q (.inr (.inr b))) ↔
          armEncode p l (.inl a) = gadgetPathRoot p l ∧ (gadget q).Adj (gadgetRoot q) (endEquiv q (some b)) from
          gluedLeftRight _ _ _ _ _ _]
      simp [arm_tip_iff, endRootAdj, endRootEdge, Fin.ext_iff]
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inr (.inl a))) (chainEquiv p l q (.inl b)) ↔
          armAdj p l (.inr a) (.inl b) from
          (gluedLeftLeft _ _ _ _ _ _).trans (armAdj_encode _ _ _ _)]
      simp [armAdj, endRootEdge]
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inr (.inl a))) (chainEquiv p l q (.inr (.inl b))) ↔
          endInnerEdge p a b from (gluedLeftLeft _ _ _ _ _ _).trans (armAdj_encode _ _ _ _)]
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq]
      constructor
      · intro h
        exact ⟨end_ne_of_adj a b h, and_or_left.mp h⟩
      · exact fun h => and_or_left.mpr h.2
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inr (.inl a))) (chainEquiv p l q (.inr (.inr b))) ↔
          armEncode p l (.inr a) = gadgetPathRoot p l ∧ (gadget q).Adj (gadgetRoot q) (endEquiv q (some b)) from
          gluedLeftRight _ _ _ _ _ _]
      simp [arm_tip_iff]
    · rw [adj_comm]
      rw [show (chain p l q).Adj (chainEquiv p l q (.inl b)) (chainEquiv p l q (.inr (.inr a))) ↔
          armEncode p l (.inl b) = gadgetPathRoot p l ∧ (gadget q).Adj (gadgetRoot q) (endEquiv q (some a)) from
          gluedLeftRight _ _ _ _ _ _]
      simp [arm_tip_iff, endRootAdj, endRootEdge, Fin.ext_iff]
    · rw [adj_comm]
      rw [show (chain p l q).Adj (chainEquiv p l q (.inr (.inl b))) (chainEquiv p l q (.inr (.inr a))) ↔
          armEncode p l (.inr b) = gadgetPathRoot p l ∧ (gadget q).Adj (gadgetRoot q) (endEquiv q (some a)) from
          gluedLeftRight _ _ _ _ _ _]
      simp [arm_tip_iff]
    · rw [show (chain p l q).Adj (chainEquiv p l q (.inr (.inr a))) (chainEquiv p l q (.inr (.inr b))) ↔
          endInnerEdge q a b from (gluedRightRight _ _ _ _ _ _).trans (endInnerAdj _ _ _)]
      simp only [ne_eq, Sum.inr.injEq]
      constructor
      · intro h
        exact ⟨end_ne_of_adj a b h, and_or_left.mp h⟩
      · exact fun h => and_or_left.mpr h.2

private theorem candidateScoresEq (n c : ℕ) : cutChainCandidateScores n c = orderedChainScores n c := by
  ext m
  simp only [cutChainCandidateScores, orderedChainScores, Set.mem_ofPred_eq]
  congr! 4 with p q
  have he : cutChainConnectedSetCount (cutChainGraph p (c - 1) q) =
      connectedSetCount (chain p (c - 1) q) := connectedSetCount_iso (chainBridge p (c - 1) q)
  rw [he]

theorem wishpool_solution : wishpool_target_prop := by
  intro n c hn hc hcn
  obtain ⟨m, hcandidate, hfeasible, hclass⟩ := conjecture_one hn hc hcn
  refine ⟨m, candidateScoresEq n c ▸ hcandidate, hfeasible, ?_⟩
  intro V _ G hG hcard hcut
  have hg := hclass V G hG hcard hcut
  change cutChainConnectedSetCount G = m ↔ _ at hg
  rw [hg]
  constructor
  · rintro ⟨p, q, hp, hpq, hsum, hs, ⟨j⟩⟩
    let i := chainBridge p (c - 1) q
    exact ⟨p, q, hp, hpq, hsum, (connectedSetCount_iso i).trans hs, ⟨j.trans i.symm⟩⟩
  · rintro ⟨p, q, hp, hpq, hsum, hs, ⟨j⟩⟩
    let i := chainBridge p (c - 1) q
    exact ⟨p, q, hp, hpq, hsum, (connectedSetCount_iso i).symm.trans hs, ⟨j.trans i⟩⟩

#print axioms wishpool_solution
