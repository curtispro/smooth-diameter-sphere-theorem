from pathlib import Path
import json,hashlib,re,html
d=Path(__file__).resolve().parent.parent
sources={k.relative_to(d).as_posix():k.read_text() for k in sorted([*d.glob('*.lean'),*d.glob('Formal/*.lean'),d/'Review-output.txt',d/'lakefile.toml',d/'lake-manifest.json',d/'lean-toolchain',d/'replay.sh',d/'verify_and_replay.py',d/'README.md',d/'KernelReplay-output.txt',*(d/'Checks'/f for f in ('README.md','check_connection_jets.py','check_band_jets.py','cap_nonzero.py','requirements.txt','expected-output.txt','clean-build.txt'))])}
assert len([k for k in sources if k.endswith('.lean')])==248
esc=html.escape
def name(f):
 k=f+'.lean'
 if f in sources:return f
 if k in sources:return k
 return 'Formal/'+k
def a(f,l,label):
 fn=name(f);assert 0<l<=len(sources[fn].splitlines())
 return '<a class="src" href="#'+fn+'@'+str(l)+'">'+esc(label)+'</a>'
def trail(*xs):
 return '<div class="trail">'+''.join(a(*x) for x in xs)+'</div>'
def item(i,title,hint,filename,l,refs):
 k=name(filename)
 c=sources[k].splitlines()
 assert c[l-1].startswith(('theorem','def'))
 j=l-1
 while j<len(c)-1 and c[j+1].strip() and (c[j+1].startswith(' ') or c[j+1].startswith('\t')):
  if c[j].endswith(':= by') and not c[j].lstrip().startswith('let'):break
  j+=1
 snip='\n'.join(c[l-1:j+1])
 if snip.endswith(':= by'):snip=snip[:-5]
 return ('<article id="a'+str(i)+'"><div class="num">'+f'{i:02}'+'</div><div class="body"><h2>'+title+'</h2><p>'+hint+'</p><div class="link">'+a(k,l,k+'  ·  L'+str(l)+' ')+'</div><details'+(' open' if i==1 else '')+'><summary>'+('Definition' if i==2 else 'Theorem statement')+'</summary><pre>'+esc(snip)+'</pre></details>'+trail(*refs)+'</div></article>')
cards=[
('What follows in Lean?', 'Assuming <code>ExoticDPR</code>, the final theorem rules out the proposed smooth diameter assertion in dimension seven and produces an alternating sequence with no pairwise diffeomorphic tail. The next section spells out this hypothesis.','RefereeConclusion',17,[('SuspensionStatement',38,'Diameter claim'),('RefereeAlternation',69,'Eventual diffeomorphism'),('RefereeInstability',21,'Alternating sequence')]),
('Which double is exotic?', 'The hypothesis says there is no diffeomorphism from the specified unit-disk double to the standard 7-sphere. Compare the action and collar with <a href="https://arxiv.org/abs/math/0610349" target="_blank" rel="noopener noreferrer">Durán, Püttmann and Rigas, §4</a>. The axiom report does not list explicit theorem arguments.','SuspensionExotic',30,[('Blakers',24,'Quaternionic map'),('Blakers',184,'Attaching map'),('OriginalMark',22,'Identification'),('SuspensionAttaching',14,'Seam'),('SuspensionAttaching',22,'Collar'),('RefereeIdentity',260,'Identity double')]),
('Proposition 1 · The marked path', 'Does the family start at the round metric, stay positively curved and end at the correct pullback? Check that the frame condition tests genuine tangent directions.','OriginalMark',47,[('MarkedDouble',462,'Angular metric'),('AngularKoszul',50,'Positive curvature'),('AngularFrame',66,'Frame existence'),('PaperTheorem',33,'Compressed map'),('Checks/check_connection_jets.py',1,'Cap identities'),('Checks/cap_nonzero.py',1,'Nonzero connection')]),
('Proposition 2 · The metric on the double', 'Follow the same tensor from the curvature test to its length distance. Verify the strict bound on arbitrary independent pairs, including at both poles.','PaperTheorem',47,[('AngularIndependent',24,'AllIndependent'),('AngularCoordinates',67,'sectionAt'),('QuotCheckMetric',42,'Connection'),('QuotCheck',32,'Curvature'),('QuotCheckMetric',189,'Sectional ratio'),('AngularConclusion',216,'Diameter'),('ExplicitDisk',316,'Intrinsic distance'),('RefereeAssembly',113,'Finite families'),('Checks/check_band_jets.py',1,'Annulus identities')]),
('Theorem A · Prescribing the diameter', 'Each power of the attaching map has a path that works for every <em>k</em> &gt; 1. Given a diameter 0 &lt; <em>D</em> &lt; π, choose <em>k</em> = π/<em>D</em>. The classification of the powers as smooth structures is external.','CompletePaper',76,[('RefereeAssembly',30,'Direct application'),('FullPrescription',36,'Finite families'),('SuspensionAttaching',33,'Example at 2π/3')]),
('Theorem B · A common limit for each small radius', 'Fix the 28 paths and a positive threshold. For every 0 &lt; <em>c</em> ≤ <em>c</em><sub>*</sub>, one lower bound for Hausdorff measure works for every admissible diameter sequence, index and marking. It may depend on <em>c</em>.','RefereeAssembly',156,[('RefereeAssembly',64,'Radius threshold'),('RefereeAssembly',66,'Threshold bounds'),('Review',37,'Closed form'),('RefereeBand',12,'Band through k = 2'),('RefereeAssembly',83,'Simultaneous scales'),('RefereeConclusion',48,'Alternation at each radius'),('RefereeAssembly',52,'Same limit'),('AngularFamily',64,'Certification'),('AngularHausdorff',19,'Measure'),('CommonSuspension',52,'Limit distance'),('SuspensionCost',41,'Polar paths')])]
body=''.join(item(i,*row) for i,row in enumerate(cards,1))
extra=trail(('Review',1,'Review.lean'),('Review-output.txt',1,'Lean output'),('Audit',1,'Core audit'),('ReviewAudit',1,'Supplementary audit'),('KernelReplay',1,'Kernel replay'),('README.md',1,'Build guide'),('Checks/clean-build.txt',1,'Clean build record'),('KernelReplay-output.txt',1,'Replay output'),('Checks/README.md',1,'Appendix A'),('Checks/expected-output.txt',1,'Python output'))
t=(d/'tools/viewer.template').read_text()
result=t.replace('%%body%%',body).replace('%%extra%%',extra).replace('%%data%%',json.dumps(sources,ensure_ascii=False).replace('<',r'\u003c'))
(d/'docs').mkdir(exist_ok=True)
(d/'docs/index.html').write_text(result)

