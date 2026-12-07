"""Rules that used to live only in agent instructions, checked instead of restated."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# README「目标」：项目负责人原话（2026-12-07），不得改写。
GOAL = '用 lean4去审计中国所有的 Math Paper 和所有能用 lean 验证的 computer science Paper。'
PRINCIPLES = [
    '只有当比直接用 Agent 进行 lean4 验证更有效、高效或能解决原 Agent 无法解决问题时才使用该项目。',
    '要做爸妈，领导，小白都能看懂的产品，做好可视化和按钮，要容易安装，容易接入使用。',
    'Agent-Friendly，Agent 是第一公民。',
    '把正确的 Paper 加到 library 里，方便复用。',
    '如果有代码或文档导致效率变低或者准确性出现问题应及时清理和整理。',
    '将以前的成果和失败/教训总结为 memory / skill（不要 Agent 判断，而是总结之前的真实结果） 方便后续Agent 使用。',
]


class AgentRuleTests(unittest.TestCase):
    def test_readme_goal_and_principles_are_verbatim(self):
        text = (ROOT / 'README.md').read_text(encoding='utf-8')
        section = text.split('\n## 目标', 1)[1].split('\n## ', 1)[0]
        body = [line.strip() for line in section.splitlines()[1:] if line.strip()]
        self.assertEqual(body[0], GOAL)
        self.assertEqual(re.findall(r'^\d+\. (.+)$', section, flags=re.M), PRINCIPLES)

    def test_agents_md_and_claude_md_are_the_same_file(self):
        self.assertEqual((ROOT / 'AGENTS.md').read_bytes(), (ROOT / 'CLAUDE.md').read_bytes())

    def test_paths_named_in_root_instructions_exist(self):
        text = (ROOT / 'CLAUDE.md').read_text(encoding='utf-8')
        spans = re.findall(r'`([^`]+)`|\]\(([^)\s]+)\)', text)
        paths = [p for span in spans for p in re.findall(r'[\w.-]*/[\w./-]*\.\w+', ''.join(span)) if not p.startswith('http')]
        self.assertTrue(paths, 'CLAUDE.md names no repo paths; this test would check nothing')
        for path in paths:
            self.assertTrue((ROOT / path).exists(), f'CLAUDE.md names a path that does not exist: {path}')

    def test_agent_guide_forbidden_list_matches_the_checker(self):
        from forge.leanrun import ALLOWED_AXIOMS
        from forge.statement import FORBIDDEN
        guide = (ROOT / 'forge' / 'AGENT_GUIDE.md').read_text(encoding='utf-8')
        forbidden_line = next(line for line in guide.splitlines() if line.startswith('不允许：'))
        words = set(re.findall(r'`([^`]+)`', forbidden_line))
        self.assertTrue(words and words <= set(FORBIDDEN), words - set(FORBIDDEN))
        axioms_line = next(line for line in guide.splitlines() if line.startswith('允许的公理只有'))
        self.assertEqual(set(re.findall(r'`([^`]+)`', axioms_line)), ALLOWED_AXIOMS)


if __name__ == '__main__':
    unittest.main()
